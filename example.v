From HB Require Import structures.
(* From Coq Require Import ssreflect ssrfun. *)

From mathcomp Require Import all_ssreflect.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.


Module M.

HB.mixin Record isMonoid (T:Type) := {
  op : T -> T ->T;
  assoc : associative op;
  e : T;
  lid : left_id e op;
  rid : right_id e op;
}.

HB.structure Definition Monoid := { T of isMonoid T }.

Declare Scope MonoidScope.
Delimit Scope MonoidScope with M.

Notation "a * b" := (op a b) : MonoidScope.

Open Scope MonoidScope.

Lemma lrinv_uniqueness (M : Monoid.type) {b c : M} (a:M)
  : b * a = e -> a * c = e -> b = c.
Proof.
  move => H1 H2.
  by rewrite -[RHS]lid -H1 -assoc H2 rid.
Qed.

HB.instance Definition _ := @isMonoid.Build nat
  muln mulnA 1 mul1n muln1.


Check @lrinv_uniqueness nat.
Check @assoc nat : associative muln.