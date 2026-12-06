import Bytestore.MemPrim.Spec

/-!
# Spike: one table per class as a named record field

A `Store` whose thirty-two class tables are thirty-two record fields rather than an `Array Table`,
to see two things:

* whether a class that is a literal — what the macro would emit — folds the thirty-two-way match
  down to one projection, with no reference counting on the table;
* what the generic path costs when the class is not a literal.

Nothing here is proved: it is a spike, and the operations are the ones of `Store.lean` with `tab`
and `modifyTab` swapped underneath, so the arithmetic and the writes are identical and only the
way a table is reached differs.
-/

namespace Bytestore
namespace MemPrim
open Schema
open Mem (Res)

variable {K : Type} [Schema K]

/-- One table per class, as fields. -/
structure Store32 (K : Type) [Schema K] where
  t0 : Table
  t1 : Table
  t2 : Table
  t3 : Table
  t4 : Table
  t5 : Table
  t6 : Table
  t7 : Table
  t8 : Table
  t9 : Table
  t10 : Table
  t11 : Table
  t12 : Table
  t13 : Table
  t14 : Table
  t15 : Table
  t16 : Table
  t17 : Table
  t18 : Table
  t19 : Table
  t20 : Table
  t21 : Table
  t22 : Table
  t23 : Table
  t24 : Table
  t25 : Table
  t26 : Table
  t27 : Table
  t28 : Table
  t29 : Table
  t30 : Table
  t31 : Table

namespace Store32

def empty : Store32 K :=
  ⟨Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty, Table.empty⟩

instance : Inhabited (Store32 K) := ⟨empty⟩

/-- The table of class `c`. A literal `c` should fold this to one projection. -/
@[inline] def tab (st : Store32 K) (c : Nat) : Table :=
  match c with
  | 0 => st.t0
  | 1 => st.t1
  | 2 => st.t2
  | 3 => st.t3
  | 4 => st.t4
  | 5 => st.t5
  | 6 => st.t6
  | 7 => st.t7
  | 8 => st.t8
  | 9 => st.t9
  | 10 => st.t10
  | 11 => st.t11
  | 12 => st.t12
  | 13 => st.t13
  | 14 => st.t14
  | 15 => st.t15
  | 16 => st.t16
  | 17 => st.t17
  | 18 => st.t18
  | 19 => st.t19
  | 20 => st.t20
  | 21 => st.t21
  | 22 => st.t22
  | 23 => st.t23
  | 24 => st.t24
  | 25 => st.t25
  | 26 => st.t26
  | 27 => st.t27
  | 28 => st.t28
  | 29 => st.t29
  | 30 => st.t30
  | 31 => st.t31
  | _ => Table.empty

/-- Replace the table of class `c`. -/
@[inline] def modifyTab (st : Store32 K) (c : Nat) (f : Table → Table) : Store32 K :=
  match st with
  | ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩ =>
    match c with
    | 0 => ⟨f t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 1 => ⟨t0, f t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 2 => ⟨t0, t1, f t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 3 => ⟨t0, t1, t2, f t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 4 => ⟨t0, t1, t2, t3, f t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 5 => ⟨t0, t1, t2, t3, t4, f t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 6 => ⟨t0, t1, t2, t3, t4, t5, f t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 7 => ⟨t0, t1, t2, t3, t4, t5, t6, f t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 8 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, f t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 9 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, f t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 10 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, f t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 11 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, f t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 12 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, f t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 13 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, f t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 14 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, f t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 15 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, f t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 16 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, f t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 17 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, f t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 18 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, f t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 19 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, f t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 20 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, f t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 21 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, f t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 22 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, f t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 23 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, f t23, t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 24 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, f t24, t25, t26, t27, t28, t29, t30, t31⟩
    | 25 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, f t25, t26, t27, t28, t29, t30, t31⟩
    | 26 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, f t26, t27, t28, t29, t30, t31⟩
    | 27 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, f t27, t28, t29, t30, t31⟩
    | 28 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, f t28, t29, t30, t31⟩
    | 29 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, f t29, t30, t31⟩
    | 30 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, f t30, t31⟩
    | 31 => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, f t31⟩
    | _ => ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31⟩

/-- `modifyTab` again, written with structure update rather than a full rebuild, to see whether
the compiler then stores one field instead of thirty-two. -/
@[inline] def modifyTabU (st : Store32 K) (c : Nat) (f : Table → Table) : Store32 K :=
  match c with
  | 0 => { st with t0 := f st.t0 }
  | 1 => { st with t1 := f st.t1 }
  | 2 => { st with t2 := f st.t2 }
  | 3 => { st with t3 := f st.t3 }
  | 4 => { st with t4 := f st.t4 }
  | 5 => { st with t5 := f st.t5 }
  | 6 => { st with t6 := f st.t6 }
  | 7 => { st with t7 := f st.t7 }
  | 8 => { st with t8 := f st.t8 }
  | 9 => { st with t9 := f st.t9 }
  | 10 => { st with t10 := f st.t10 }
  | 11 => { st with t11 := f st.t11 }
  | 12 => { st with t12 := f st.t12 }
  | 13 => { st with t13 := f st.t13 }
  | 14 => { st with t14 := f st.t14 }
  | 15 => { st with t15 := f st.t15 }
  | 16 => { st with t16 := f st.t16 }
  | 17 => { st with t17 := f st.t17 }
  | 18 => { st with t18 := f st.t18 }
  | 19 => { st with t19 := f st.t19 }
  | 20 => { st with t20 := f st.t20 }
  | 21 => { st with t21 := f st.t21 }
  | 22 => { st with t22 := f st.t22 }
  | 23 => { st with t23 := f st.t23 }
  | 24 => { st with t24 := f st.t24 }
  | 25 => { st with t25 := f st.t25 }
  | 26 => { st with t26 := f st.t26 }
  | 27 => { st with t27 := f st.t27 }
  | 28 => { st with t28 := f st.t28 }
  | 29 => { st with t29 := f st.t29 }
  | 30 => { st with t30 := f st.t30 }
  | 31 => { st with t31 := f st.t31 }
  | _ => st

/-- `modifyTab` a third way: take the table out and put a placeholder in its place before `f`
runs, as `Array.modify` does, so that the memories inside it are not shared while they are
written. -/
@[inline] def modifyTabS (st : Store32 K) (c : Nat) (f : Table → Table) : Store32 K :=
  match c with
  | 0 =>
    match st with
    | ⟨t, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨f t, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 1 =>
    match st with
    | ⟨u0, t, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, f t, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 2 =>
    match st with
    | ⟨u0, u1, t, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, f t, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 3 =>
    match st with
    | ⟨u0, u1, u2, t, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, f t, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 4 =>
    match st with
    | ⟨u0, u1, u2, u3, t, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, f t, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 5 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, t, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, f t, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 6 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, t, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, f t, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 7 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, t, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, f t, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 8 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, t, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, f t, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 9 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, t, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, f t, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 10 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, t, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, f t, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 11 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, t, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, f t, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 12 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, t, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, f t, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 13 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, t, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, f t, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 14 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, t, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, f t, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 15 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, t, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, f t, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 16 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, t, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, f t, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 17 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, t, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, f t, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 18 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, t, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, f t, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 19 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, t, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, f t, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 20 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, t, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, f t, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 21 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, t, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, f t, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 22 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, t, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, f t, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 23 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, t, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, f t, u24, u25, u26, u27, u28, u29, u30, u31⟩
  | 24 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, t, u25, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, f t, u25, u26, u27, u28, u29, u30, u31⟩
  | 25 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, t, u26, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, f t, u26, u27, u28, u29, u30, u31⟩
  | 26 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, t, u27, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, f t, u27, u28, u29, u30, u31⟩
  | 27 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, t, u28, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, f t, u28, u29, u30, u31⟩
  | 28 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, t, u29, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, f t, u29, u30, u31⟩
  | 29 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, t, u30, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, f t, u30, u31⟩
  | 30 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, t, u31⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, f t, u31⟩
  | 31 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, t⟩ =>
      ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, f t⟩
  | _ => st

/-- Replace the table of class `c` and return a value from the same pass, the table taken out
before `f` runs. This is what `alloc` needs: reading the table and then writing it leaves the
record holding a second reference, and then the write copies the whole memory. -/
@[inline] def modifyGet {α : Type} (st : Store32 K) (c : Nat) (f : Table → α × Table) :
    α × Store32 K :=
  match c with
  | 0 =>
    match st with
    | ⟨t, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨t', u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 1 =>
    match st with
    | ⟨u0, t, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, t', u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 2 =>
    match st with
    | ⟨u0, u1, t, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, t', u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 3 =>
    match st with
    | ⟨u0, u1, u2, t, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, t', u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 4 =>
    match st with
    | ⟨u0, u1, u2, u3, t, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, t', u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 5 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, t, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, t', u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 6 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, t, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, t', u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 7 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, t, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, t', u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 8 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, t, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, t', u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 9 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, t, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, t', u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 10 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, t, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, t', u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 11 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, t, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, t', u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 12 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, t, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, t', u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 13 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, t, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, t', u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 14 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, t, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, t', u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 15 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, t, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, t', u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 16 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, t, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, t', u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 17 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, t, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, t', u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 18 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, t, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, t', u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 19 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, t, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, t', u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 20 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, t, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, t', u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 21 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, t, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, t', u22, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 22 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, t, u23, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, t', u23, u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 23 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, t, u24, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, t', u24, u25, u26, u27, u28, u29, u30, u31⟩)
  | 24 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, t, u25, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, t', u25, u26, u27, u28, u29, u30, u31⟩)
  | 25 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, t, u26, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, t', u26, u27, u28, u29, u30, u31⟩)
  | 26 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, t, u27, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, t', u27, u28, u29, u30, u31⟩)
  | 27 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, t, u28, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, t', u28, u29, u30, u31⟩)
  | 28 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, t, u29, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, t', u29, u30, u31⟩)
  | 29 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, t, u30, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, t', u30, u31⟩)
  | 30 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, t, u31⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, t', u31⟩)
  | 31 =>
    match st with
    | ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, t⟩ =>
      match f t with
      | (a, t') => (a, ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, t'⟩)
  | _ => ((f Table.empty).1, st)

/-! ## The operations, as in `Store.lean` -/

@[inline] def alive (st : Store32 K) {k : K} (p : Ptr k) : Bool :=
  aliveRaw (st.tab (cls k)) (kindIdx k) p.raw

@[inline] def get (st : Store32 K) {k : K} (p : Ptr k) (f : Field k) : Ty f :=
  if st.alive p then (codec f).decN (readF (st.tab (cls k)) (slotBase (slotWidth k) p.raw) f)
  else dflt f

@[inline] def set (st : Store32 K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Store32 K :=
  if st.alive p then
    st.modifyTab (cls k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, (writeFieldIn (Res.reserve fld (slotEnd (slotWidth k) p.raw))
          (slotBase (slotWidth k) p.raw + index f) f v
          (fit_of_index f (Nat.le_refl _))).release, next, head⟩
  else st

@[inline] def alloc (st : Store32 K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × Store32 K :=
  match claim (st.tab (cls k)) (kindIdx k) with
  | (r, ⟨hdr, fld, next, head⟩) =>
    (⟨r⟩, st.modifyTab (cls k) fun _ =>
      ⟨hdr, (initFieldsIn (K := K) (Res.reserve fld (slotEnd (slotWidth k) r))
        (slotBase (slotWidth k) r) (slotWidth k) init (Nat.le_refl _) (Nat.le_refl _)
        (fields k)).release, next, head⟩)

@[inline] def free (st : Store32 K) {k : K} (p : Ptr k) : Store32 K :=
  if st.alive p then st.modifyTab (cls k) (freeAt · p.raw) else st

/-! ## The same two writes through `modifyTabU` -/

@[inline] def setU (st : Store32 K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Store32 K :=
  if st.alive p then
    st.modifyTabU (cls k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, (writeFieldIn (Res.reserve fld (slotEnd (slotWidth k) p.raw))
          (slotBase (slotWidth k) p.raw + index f) f v
          (fit_of_index f (Nat.le_refl _))).release, next, head⟩
  else st

@[inline] def allocU (st : Store32 K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × Store32 K :=
  match claim (st.tab (cls k)) (kindIdx k) with
  | (r, ⟨hdr, fld, next, head⟩) =>
    (⟨r⟩, st.modifyTabU (cls k) fun _ =>
      ⟨hdr, (initFieldsIn (K := K) (Res.reserve fld (slotEnd (slotWidth k) r))
        (slotBase (slotWidth k) r) (slotWidth k) init (Nat.le_refl _) (Nat.le_refl _)
        (fields k)).release, next, head⟩)

@[inline] def setS (st : Store32 K) {k : K} (p : Ptr k) (f : Field k) (v : Ty f) : Store32 K :=
  if st.alive p then
    st.modifyTabS (cls k) fun t =>
      match t with
      | ⟨hdr, fld, next, head⟩ =>
        ⟨hdr, (writeFieldIn (Res.reserve fld (slotEnd (slotWidth k) p.raw))
          (slotBase (slotWidth k) p.raw + index f) f v
          (fit_of_index f (Nat.le_refl _))).release, next, head⟩
  else st

/-- `alloc` in one pass: the table is taken out, claimed, filled and put back. -/
@[inline] def allocG (st : Store32 K) (k : K) (init : (f : Field k) → Ty f) :
    Ptr k × Store32 K :=
  st.modifyGet (cls k) fun t =>
    match claim t (kindIdx k) with
    | (r, ⟨hdr, fld, next, head⟩) =>
      (⟨r⟩,
        ⟨hdr, (initFieldsIn (K := K) (Res.reserve fld (slotEnd (slotWidth k) r))
          (slotBase (slotWidth k) r) (slotWidth k) init (Nat.le_refl _) (Nat.le_refl _)
          (fields k)).release, next, head⟩)

end Store32

end MemPrim
end Bytestore
