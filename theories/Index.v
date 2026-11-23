(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Kleene3.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From KAllen Require Import Chronon.
From KAllen Require Import Instant.
From KAllen Require Import Interval.
From KAllen Require Import Allen.

(* The key of a search tree over intervals, and the test that decides whether
 * a subtree is searched. A key stands for every interval below it and holds
 * two intervals: a hull, which each of them refines, and a kernel, which
 * refines each of them. A relation that is [Kleene3.false] on the hull is
 * [Kleene3.false] on every interval below, and one that is [Kleene3.true]
 * on an interval below is [Kleene3.true] on the kernel; so a subtree can be
 * left out without losing an interval that matches.
 *)
Module Index. (* Index *)

Local Open Scope kallen_interval_scope.

(* The hull, then the kernel. The kernel of several intervals can have an
 * end with no chronon, so a key is not asked to be valid.
 *)
Inductive Key : Type :=
  | introduction
    : Interval -> Interval -> Key.

(* [Key -> Interval] *)
Definition hull := fun (k : Key) .
  match k with
  | Index.introduction h _ => h
  end.

(* [Key -> Interval] *)
Definition kernel := fun (k : Key) .
  match k with
  | Index.introduction _ n => n
  end.

(* The key of one interval. *)
(* [Interval -> Key] *)
Definition leaf := fun (x : Interval) . Index.introduction x x.

(* The key of everything below two keys. *)
(* [Key -> Key -> Key] *)
Definition union := fun (k1 : Key) (k2 : Key) .
  Index.introduction
    (Interval.span (hull k1) (hull k2))
    (Interval.intersection (kernel k1) (kernel k2)).

(* [x] is one of the intervals that [k] stands for. *)
(* [Key -> Interval -> Prop] *)
Definition Covers := fun (k : Key) (x : Interval) .
  hull k [= x /\ x [= kernel k.

(* What a search asks of an interval: [MustMatch], that the relation is
 * [Kleene3.true], so the interval must match, or [MayMatch], that it is not
 * [Kleene3.false], so the interval may match.
 *)
Inductive Mode : Type :=
  | MustMatch : Mode
  | MayMatch  : Mode.

(* [Kleene3 -> Bool] *)
Definition is_true := fun (v : Kleene3) .
  match v with
  | Kleene3.true    => true
  | Kleene3.unknown => false
  | Kleene3.false   => false
  end.

(* [Kleene3 -> Bool] *)
Definition is_not_false := fun (v : Kleene3) .
  match v with
  | Kleene3.true    => true
  | Kleene3.unknown => true
  | Kleene3.false   => false
  end.

(* Whether [x] matches in the mode [MustMatch]: the relation [r] is
 * [Kleene3.true] from [x] to [q].
 *)
(* [Allen.Relation -> Interval -> Interval -> Bool] *)
Definition must_match :=
  fun (r : Allen.Relation) (x : Interval) (q : Interval) .
  is_true (Allen.holds r x q).

(* Whether [x] matches in the mode [MayMatch]: the relation [r] is not
 * [Kleene3.false] from [x] to [q].
 *)
(* [Allen.Relation -> Interval -> Interval -> Bool] *)
Definition may_match :=
  fun (r : Allen.Relation) (x : Interval) (q : Interval) .
  is_not_false (Allen.holds r x q).

(* Whether [x] is an answer to the search for the intervals in relation [r]
 * to [q].
 *)
(* [Mode -> Allen.Relation -> Interval -> Interval -> Bool] *)
Definition is_match :=
  fun (m : Mode) (r : Allen.Relation) (x : Interval) (q : Interval) .
  match m with
  | MustMatch => must_match r x q
  | MayMatch  => may_match r x q
  end.

(* Whether the subtree under [k] is searched. In both modes it is left out
 * when the relation is [Kleene3.false] on the hull. In the mode [MustMatch]
 * it is also left out when the relation is not [Kleene3.true] on the kernel.
 *)
(* [Mode -> Allen.Relation -> Key -> Interval -> Bool] *)
Definition is_consistent :=
  fun (m : Mode) (r : Allen.Relation) (k : Key) (q : Interval) .
  match m with
  | MustMatch => (may_match r (hull k) q && must_match r (kernel k) q)%bool
  | MayMatch  => may_match r (hull k) q
  end.

Module covering. (* covering *)

(* The key of an interval covers that interval. *)
(* covering.leaf *)
Theorem leaf : forall (x : Interval) . Covers (leaf x) x.
Proof.
  intro x.
  simpl Covers in |- *.
  ipso
    (conjoin
      (Interval.refinement.reflexivity &x),
      (Interval.refinement.reflexivity &x)).
Qed.

Module union. (* covering.union *)

(* The union of two keys covers every interval that the first covers. *)
(* covering.union.left *)
Theorem left
  : forall (k1 : Key) (k2 : Key) (x : Interval) .
      Covers k1 x -> Covers (union k1 k2) x.
Proof.
  intros k1 k2 x h.
  simpl Covers in &h |- *.
  match &h with | below above end.
  ipso
    (conjoin
      (Interval.refinement.transitivity
        (Interval.span.left.refinement (hull &k1) (hull &k2))
        &below),
      (Interval.refinement.transitivity
        &above
        (Interval.intersection.left.refinement (kernel &k1) (kernel &k2)))).
Qed.

(* The union of two keys covers every interval that the second covers. *)
(* covering.union.right *)
Theorem right
  : forall (k1 : Key) (k2 : Key) (x : Interval) .
      Covers k2 x -> Covers (union k1 k2) x.
Proof.
  intros k1 k2 x h.
  simpl Covers in &h |- *.
  match &h with | below above end.
  ipso
    (conjoin
      (Interval.refinement.transitivity
        (Interval.span.right.refinement (hull &k1) (hull &k2))
        &below),
      (Interval.refinement.transitivity
        &above
        (Interval.intersection.right.refinement (kernel &k1) (kernel &k2)))).
Qed.

End union. (* covering.union *)

End covering. (* covering *)

Module consistency. (* consistency *)

(* Soundness of the search. A subtree whose key covers a matching interval
 * is searched: no valid interval that answers a search with a valid query is
 * lost by leaving subtrees out.
 *)
(* consistency.soundness *)
Theorem soundness
  : forall (m : Mode) (r : Allen.Relation) (k : Key) (x : Interval) (q : Interval) .
      Covers k x ->
      Interval.is_valid x = true ->
      Interval.is_valid q = true ->
      is_match m r x q = true ->
      is_consistent m r k q = true.
Proof.
  intros m r k x q cover vx vq.
  simpl Covers in &cover.
  match &cover with | below above end.
  lemma conjunction
    : forall (u : Bool) (v : Bool) . u = true -> v = true -> (u && v)%bool = true.
  {
    intros u v e1 e2.
    leibniz &e1, &e2 in |- *.
    ipso (Identity.reflexivity _).
  }
  lemma weakening
    : forall (v : Kleene3) . is_true v = true -> is_not_false v = true.
  {
    intro v.
    match &v with | | | end.
    - intro h.
      ipso (Identity.reflexivity _).
    - intro h.
      ipso (Identity.reflexivity _).
    - intro h.
      ipso &h.
  }
  lemma hull_rule
    : is_not_false (Allen.holds r x q) = true ->
      is_not_false (Allen.holds r (hull k) q) = true.
  {
    match (Allen.holds &r (hull &k) &q) with | | | end |- e.
    - intro h.
      ipso (Identity.reflexivity _).
    - intro h.
      ipso (Identity.reflexivity _).
    - intro h.
      let proof n :=
        Allen.holding.falsity.narrowing
          &r
          &vx
          &vq
          &below
          (Interval.refinement.reflexivity &q)
          &e.
      leibniz &n in &h.
      ipso &h.
  }
  lemma kernel_rule
    : is_true (Allen.holds r x q) = true ->
      is_true (Allen.holds r (kernel k) q) = true.
  {
    match (Allen.holds &r &x &q) with | | | end |- e.
    - intro h.
      leibniz
        (Allen.holding.truth.narrowing
          &r
          &above
          (Interval.refinement.reflexivity &q)
          &e)
        in |- *.
      ipso (Identity.reflexivity _).
    - intro h.
      lemma absurd : false = true.
      {
        ipso &h.
      }
      ex &absurd quodlibet.
    - intro h.
      lemma absurd : false = true.
      {
        ipso &h.
      }
      ex &absurd quodlibet.
  }
  match &m with | | end.
  - intro h.
    ipso
      (&conjunction
        _ _
        (&hull_rule (&weakening _ &h))
        (&kernel_rule &h)).
  - intro h.
    ipso (&hull_rule &h).
Qed.

(* Exactness at a leaf. On the key of one interval the test is the match
 * itself, so a leaf needs no second test.
 *)
(* consistency.exactness *)
Theorem exactness
  : forall (m : Mode) (r : Allen.Relation) (x : Interval) (q : Interval) .
      is_consistent m r (leaf x) q = is_match m r x q.
Proof.
  intros m r x q.
  lemma absorption
    : forall (v : Kleene3) . (is_not_false v && is_true v)%bool = is_true v.
  {
    intro v.
    match &v with | | | end; ipso (Identity.reflexivity _).
  }
  match &m with | | end.
  - ipso (&absorption (Allen.holds &r &x &q)).
  - ipso (Identity.reflexivity _).
Qed.

End consistency. (* consistency *)

End Index. (* Index *)
