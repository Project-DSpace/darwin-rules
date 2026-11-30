-- Probe of the Lean 4.34.0 character and UTF-8 functions that the
-- BendTT parser depends on. Run with `lean --run probe.lean`.
-- Output is read by facts.sh and recorded in ../FACTS.md.

def tryUtf8 (name : String) (bs : List UInt8) : IO Unit := do
  let r := (String.fromUTF8? (ByteArray.mk bs.toArray)).isSome
  IO.println s!"fromUTF8? {name}: {r}"

def main : IO Unit := do
  let mut ws : Array Nat := #[]
  let mut an : Array Nat := #[]
  for i in [0:256] do
    let c := Char.ofUInt8 i.toUInt8
    if c.isWhitespace then ws := ws.push i
    if c.isAlphanum then an := an.push i
  IO.println s!"isWhitespace bytes: {ws}"
  IO.println s!"isAlphanum bytes: {an}"
  -- Char.ofUInt8 maps byte b to code point b
  let mut ok := true
  for i in [0:256] do
    if (Char.ofUInt8 i.toUInt8).toNat != i then ok := false
  IO.println s!"ofUInt8 is identity on code points: {ok}"
  tryUtf8 "empty" []
  tryUtf8 "ascii" [0x41]
  tryUtf8 "nul" [0x00]
  tryUtf8 "lone continuation 80" [0x80]
  tryUtf8 "lone FF" [0xFF]
  tryUtf8 "lone C2" [0xC2]
  tryUtf8 "C2 A0 (U+00A0)" [0xC2, 0xA0]
  tryUtf8 "overlong C0 80" [0xC0, 0x80]
  tryUtf8 "overlong C1 BF" [0xC1, 0xBF]
  tryUtf8 "overlong E0 80 80" [0xE0, 0x80, 0x80]
  tryUtf8 "overlong E0 9F BF" [0xE0, 0x9F, 0xBF]
  tryUtf8 "E0 A0 80 (U+0800)" [0xE0, 0xA0, 0x80]
  tryUtf8 "surrogate ED A0 80" [0xED, 0xA0, 0x80]
  tryUtf8 "surrogate ED BF BF" [0xED, 0xBF, 0xBF]
  tryUtf8 "ED 9F BF (U+D7FF)" [0xED, 0x9F, 0xBF]
  tryUtf8 "EE 80 80 (U+E000)" [0xEE, 0x80, 0x80]
  tryUtf8 "overlong F0 80 80 80" [0xF0, 0x80, 0x80, 0x80]
  tryUtf8 "overlong F0 8F BF BF" [0xF0, 0x8F, 0xBF, 0xBF]
  tryUtf8 "F0 90 80 80 (U+10000)" [0xF0, 0x90, 0x80, 0x80]
  tryUtf8 "F4 8F BF BF (U+10FFFF)" [0xF4, 0x8F, 0xBF, 0xBF]
  tryUtf8 "F4 90 80 80 (above U+10FFFF)" [0xF4, 0x90, 0x80, 0x80]
  tryUtf8 "F5 80 80 80" [0xF5, 0x80, 0x80, 0x80]
  tryUtf8 "F8 88 80 80 80" [0xF8, 0x88, 0x80, 0x80, 0x80]
  tryUtf8 "truncated E2 88" [0xE2, 0x88]
  tryUtf8 "truncated F0 9F 98" [0xF0, 0x9F, 0x98]
  tryUtf8 "E2 88 80 (forall)" [0xE2, 0x88, 0x80]
  tryUtf8 "BOM EF BB BF" [0xEF, 0xBB, 0xBF]
  tryUtf8 "C2 41 (lead then ascii)" [0xC2, 0x41]
