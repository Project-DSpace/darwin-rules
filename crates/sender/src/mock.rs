//! A stand-in JSON-RPC node for the tests: a local HTTP server on its own
//! threads, which answers each request with a function of its method and
//! parameters, and records the method and the parameters of every request.
//! [`crate::chain`] connects to it as it connects to a real node, by its
//! URL.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::{Arc, Mutex};

use alloy::primitives::Address;
use serde_json::{Value, json};

/// An answer: a result, or an error with its code, its message and its
/// data (hex).
pub type Reply = Result<Value, (i64, String, Option<String>)>;

type Handler = dyn Fn(&str, &[Value]) -> Reply + Send + Sync;

/// The requests so far, in order: the method and the parameters of each.
type Calls = Mutex<Vec<(String, Vec<Value>)>>;

/// The methods whose second parameter is the block of the state that the
/// node uses.
const AT_A_BLOCK: [&str; 3] = ["eth_call", "eth_getCode", "eth_estimateGas"];

/// A running stand-in node.
pub struct Node {
    /// The node's URL, for [`crate::chain::connect`].
    pub url: String,
    calls: Arc<Calls>,
}

impl Node {
    /// Starts a node that answers each request with `handler(method, params)`.
    pub fn start(handler: impl Fn(&str, &[Value]) -> Reply + Send + Sync + 'static) -> Node {
        let listener = TcpListener::bind("127.0.0.1:0").expect("binding the stand-in node");
        let url = format!("http://{}/", listener.local_addr().expect("the stand-in node's address"));
        let calls = Arc::new(Mutex::new(Vec::new()));
        let handler: Arc<Handler> = Arc::new(handler);
        let seen = calls.clone();
        std::thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(stream) = stream else { break };
                let (h, m) = (handler.clone(), seen.clone());
                std::thread::spawn(move || serve(stream, &*h, &m));
            }
        });
        Node { url, calls }
    }

    /// The methods of the requests so far, in order.
    pub fn methods(&self) -> Vec<String> {
        self.calls.lock().expect("the list of requests").iter().map(|(m, _)| m.clone()).collect()
    }

    /// The parameters of each request of `method` so far, in order.
    pub fn params_of(&self, method: &str) -> Vec<Vec<Value>> {
        let calls = self.calls.lock().expect("the list of requests");
        calls.iter().filter(|(m, _)| m == method).map(|(_, p)| p.clone()).collect()
    }

    /// The method and the block argument ([`block_of`]) of each request so
    /// far of `eth_call`, `eth_getCode` and `eth_estimateGas`, in order.
    pub fn blocks(&self) -> Vec<(String, Option<String>)> {
        self.calls
            .lock()
            .expect("the list of requests")
            .iter()
            .filter(|(m, _)| AT_A_BLOCK.contains(&m.as_str()))
            .map(|(m, p)| (m.clone(), block_of(p).map(str::to_string)))
            .collect()
    }
}

/// Answers the requests on one connection until the client closes it.
fn serve(stream: TcpStream, handler: &Handler, calls: &Calls) {
    let Ok(read_half) = stream.try_clone() else { return };
    let mut reader = BufReader::new(read_half);
    let mut out = stream;
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line).unwrap_or(0) == 0 {
            return;
        }
        let mut length = 0usize;
        loop {
            line.clear();
            if reader.read_line(&mut line).unwrap_or(0) == 0 {
                return;
            }
            let l = line.trim_end();
            if l.is_empty() {
                break;
            }
            if let Some((name, value)) = l.split_once(':')
                && name.eq_ignore_ascii_case("content-length")
            {
                length = value.trim().parse().unwrap_or(0);
            }
        }
        let mut body = vec![0u8; length];
        if reader.read_exact(&mut body).is_err() {
            return;
        }
        let request: Value = serde_json::from_slice(&body).unwrap_or(Value::Null);
        let answer = match &request {
            Value::Array(list) => Value::Array(list.iter().map(|r| answer(r, handler, calls)).collect()),
            r => answer(r, handler, calls),
        };
        let (status, text) = if has_code(&answer, CLOSED) {
            return;
        } else if has_code(&answer, NO_ANSWER) {
            ("500 Internal Server Error", String::new())
        } else if has_code(&answer, NOT_JSON) {
            ("200 OK", "<html>".to_string())
        } else {
            ("200 OK", answer.to_string())
        };
        let head =
            format!("HTTP/1.1 {status}\r\ncontent-type: application/json\r\ncontent-length: {}\r\n\r\n", text.len());
        if out
            .write_all(head.as_bytes())
            .and_then(|()| out.write_all(text.as_bytes()))
            .and_then(|()| out.flush())
            .is_err()
        {
            return;
        }
    }
}

fn answer(r: &Value, handler: &Handler, calls: &Calls) -> Value {
    let id = r.get("id").cloned().unwrap_or(Value::Null);
    let method = r.get("method").and_then(Value::as_str).unwrap_or("");
    let params = r.get("params").and_then(Value::as_array).cloned().unwrap_or_default();
    calls.lock().expect("the list of requests").push((method.to_string(), params.clone()));
    match handler(method, &params) {
        Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }),
        Err((code, message, data)) => {
            let mut e = json!({ "code": code, "message": message });
            if let Some(d) = data {
                e["data"] = Value::String(d);
            }
            json!({ "jsonrpc": "2.0", "id": id, "error": e })
        }
    }
}

/// Bytes as a JSON-RPC data value.
pub fn hex(b: &[u8]) -> Value {
    Value::String(format!("0x{}", form::hex(b)))
}

/// A number as a JSON-RPC quantity.
pub fn quantity(n: u64) -> Value {
    Value::String(format!("{n:#x}"))
}

/// The answer of a node to a method that it does not have.
pub fn no_method(method: &str) -> (i64, String, Option<String>) {
    (-32601, format!("the stand-in node has no method {method}"), None)
}

/// The error code of [`no_answer`]: the smallest `i64`, which no other
/// answer of the tests uses.
const NO_ANSWER: i64 = i64::MIN;

/// An error that the stand-in node does not send as a JSON-RPC answer: in
/// its place, the node sends the HTTP status 500 with an empty body. The
/// client then gets an error of the transport, and no answer of the node.
pub fn no_answer() -> (i64, String, Option<String>) {
    (NO_ANSWER, String::new(), None)
}

/// The error codes of [`closed`] and of [`not_json`], which no other answer
/// of the tests uses.
const CLOSED: i64 = i64::MIN + 1;
const NOT_JSON: i64 = i64::MIN + 2;

/// As [`no_answer`], but the stand-in node closes the connection and sends
/// nothing.
pub fn closed() -> (i64, String, Option<String>) {
    (CLOSED, String::new(), None)
}

/// As [`no_answer`], but the stand-in node sends the HTTP status 200 with a
/// body that is not JSON.
pub fn not_json() -> (i64, String, Option<String>) {
    (NOT_JSON, String::new(), None)
}

/// Whether `answer`, or one answer of the batch `answer`, is an error with
/// the code `code`.
fn has_code(answer: &Value, code: i64) -> bool {
    let one = |a: &Value| a["error"]["code"].as_i64() == Some(code);
    match answer {
        Value::Array(list) => list.iter().any(one),
        a => one(a),
    }
}

/// An address in a JSON value.
pub fn address(v: &Value) -> Option<Address> {
    crate::config::parse_address(v.as_str()?).ok()
}

/// The `to` and the input data of the call in the parameters of `eth_call`
/// or `eth_estimateGas`.
pub fn call_of(params: &[Value]) -> (Option<Address>, Vec<u8>) {
    let Some(tx) = params.first() else { return (None, vec![]) };
    let input =
        tx.get("input").or_else(|| tx.get("data")).and_then(Value::as_str).and_then(form::unhex).unwrap_or_default();
    (tx.get("to").and_then(address), input)
}

/// The block argument in the parameters of `eth_call`, `eth_getCode` or
/// `eth_estimateGas` (the second parameter): a tag such as `latest`, or a
/// block number as a JSON-RPC quantity. `None` when the request has no
/// block argument.
pub fn block_of(params: &[Value]) -> Option<&str> {
    params.get(1).and_then(Value::as_str)
}

/// The answer to `eth_getBlockByNumber` for the block `head`: its number,
/// time and gas limit, the fields that [`crate::chain::Chain::head`] reads.
pub fn block(head: crate::chain::Head) -> Value {
    json!({
        "number": quantity(head.number),
        "timestamp": quantity(head.timestamp),
        "gasLimit": quantity(head.gas_limit),
    })
}
