//! Lean's `List`, as a shared singly linked list.
//!
//! The kernel conses onto contexts, environments, spines and guard tags
//! and keeps the old list (a `Ctx` grows by one binder and the outer one is
//! still used), so the port uses a persistent list, as Lean's is.
//! Dropping a long list is iterative, so a long list cannot exhaust the
//! stack when it is freed.

use alloc::rc::Rc;

use crate::meter::{Lim, Meter};

/// One cell of a [`List`].
pub struct Cons<T> {
    pub head: T,
    pub tail: List<T>,
}

/// A persistent list: `List(None)` is `[]`, a cell is `head :: tail`.
pub struct List<T>(pub Option<Rc<Cons<T>>>);

impl<T> Clone for List<T> {
    fn clone(&self) -> Self {
        List(self.0.clone())
    }
}

impl<T> Default for List<T> {
    fn default() -> Self {
        List(None)
    }
}

impl<T> List<T> {
    /// `[]`.
    pub fn nil() -> List<T> {
        List(None)
    }

    /// `head :: tail`, counting one allocation unit.
    pub fn cons(m: &mut Meter, head: T, tail: &List<T>) -> Lim<List<T>> {
        m.alloc(1)?;
        Ok(List(Some(Rc::new(Cons { head, tail: tail.clone() }))))
    }

    /// Whether the list is `[]`.
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// The first cell, as `(head, tail)`, or `None` for `[]`.
    pub fn uncons(&self) -> Option<(&T, &List<T>)> {
        self.0.as_deref().map(|c| (&c.head, &c.tail))
    }

    /// The elements, from the head.
    pub fn iter(&self) -> Iter<'_, T> {
        Iter { next: self.0.as_deref() }
    }

    /// Lean's `List.length`.
    pub fn len(&self) -> u64 {
        let mut n: u64 = 0;
        for _ in self.iter() {
            n += 1;
        }
        n
    }

    /// Lean's `l[i]?`.
    pub fn get(&self, i: u64) -> Option<&T> {
        for (j, x) in (0_u64..).zip(self.iter()) {
            if j == i {
                return Some(x);
            }
        }
        None
    }
}

/// An iterator over a [`List`], from the head.
pub struct Iter<'a, T> {
    next: Option<&'a Cons<T>>,
}

impl<'a, T> Iterator for Iter<'a, T> {
    type Item = &'a T;
    fn next(&mut self) -> Option<&'a T> {
        let c = self.next?;
        self.next = c.tail.0.as_deref();
        Some(&c.head)
    }
}

impl<T> Drop for Cons<T> {
    fn drop(&mut self) {
        // Free the cells of a long tail one by one: a cell that only this
        // list holds gives up its own tail before it is freed.
        let mut next = self.tail.0.take();
        while let Some(rc) = next {
            match Rc::try_unwrap(rc) {
                Ok(mut cell) => next = cell.tail.0.take(),
                Err(_) => break,
            }
        }
    }
}
