(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Base.Kleene3.
From JW Require Import Data.Comparable.
From JW Require Import Data.Number.Binary.Bin.
From JW Require Import Data.Number.Binary.Bin0.
From JW Require Import Data.Option.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From KAllen Require Import Chronon.
From KAllen Require Import Instant.
From KAllen Require Import Interval.

(* The 13 relations of Allen between two intervals, each returning one of three
 * values. Time is counted in chronons and both ends of an interval belong to
 * it, so two intervals meet when the second starts at the chronon after the
 * end of the first, and one is before the other when a chronon lies between
 * them.
 *
 * A relation is a conjunction of comparisons of ends. Its result is sound:
 * [Kleene3.true] holds for every pair of worlds and [Kleene3.false] for
 * none. It is not complete: a conjunction can be [Kleene3.unknown] although
 * every pair of worlds agrees, because each comparison is evaluated alone.
 *)
Module Allen. (* Allen *)

Local Open Scope kallen_chronon_scope.
Local Open Scope kallen_interval_scope.

(* For [a, b] and [c, d], with [s] the next chronon: [s b < c]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition before := fun (x : Interval) (y : Interval) .
  Instant.lt
    (Instant.saturating_successor (Interval.upper_end x))
    (Interval.lower_end y).

(* [b < c] and [c <= s b]. The first comparison is needed where [b] has no
 * next chronon: there [s b] is [b], and an interval that starts at [b] does
 * not meet this one.
 *)
(* [Interval -> Interval -> Kleene3] *)
Definition meets := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.lt (Interval.upper_end x) (Interval.lower_end y))
    (Instant.le
      (Interval.lower_end y)
      (Instant.saturating_successor (Interval.upper_end x))).

(* [a < c], [c <= b] and [b < d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition overlaps := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Kleene3.and
      (Instant.lt (Interval.lower_end x) (Interval.lower_end y))
      (Instant.le (Interval.lower_end y) (Interval.upper_end x)))
    (Instant.lt (Interval.upper_end x) (Interval.upper_end y)).

(* [a = c] and [b < d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition starts := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.eq (Interval.lower_end x) (Interval.lower_end y))
    (Instant.lt (Interval.upper_end x) (Interval.upper_end y)).

(* [c < a] and [b < d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition during := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.lt (Interval.lower_end y) (Interval.lower_end x))
    (Instant.lt (Interval.upper_end x) (Interval.upper_end y)).

(* [c < a] and [b = d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition finishes := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.lt (Interval.lower_end y) (Interval.lower_end x))
    (Instant.eq (Interval.upper_end x) (Interval.upper_end y)).

(* [a = c] and [b = d]. *)
(* [Interval -> Interval -> Kleene3] *)
Definition equals := fun (x : Interval) (y : Interval) .
  Kleene3.and
    (Instant.eq (Interval.lower_end x) (Interval.lower_end y))
    (Instant.eq (Interval.upper_end x) (Interval.upper_end y)).

(* The other six relations are the first six with the two intervals
 * exchanged, so every law of a relation is a law of its converse.
 *)

(* [Interval -> Interval -> Kleene3] *)
Definition after := fun (x : Interval) (y : Interval) . before y x.

(* [Interval -> Interval -> Kleene3] *)
Definition met_by := fun (x : Interval) (y : Interval) . meets y x.

(* [Interval -> Interval -> Kleene3] *)
Definition overlapped_by := fun (x : Interval) (y : Interval) . overlaps y x.

(* [Interval -> Interval -> Kleene3] *)
Definition started_by := fun (x : Interval) (y : Interval) . starts y x.

(* [Interval -> Interval -> Kleene3] *)
Definition contains := fun (x : Interval) (y : Interval) . during y x.

(* [Interval -> Interval -> Kleene3] *)
Definition finished_by := fun (x : Interval) (y : Interval) . finishes y x.

(* In the laws below [a] and [b] are a world of [x], and [c] and [d] a world
 * of [y]. No law asks that an interval is valid: an interval that has a
 * world has valid ends.
 *)

Module before. (* before *)

Module truth. (* before.truth *)

(* Soundness of [Kleene3.true]. If [before x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y] the saturating successor of the
 * end of [x] precedes the start of [y].
 *)
(* before.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      before x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      Chronon.saturating_successor b < c.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl before in &t.
  ipso
    (Instant.lt.truth.soundness
      _ _ _ _
      &t
      (Instant.succession.saturating.completion _ _ &upper1)
      &lower2).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [before x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* before.truth.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      before x y = Kleene3.true ->
      before x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | lower2 _ end.
  simpl before in &t.
  ipso
    (Instant.lt.truth.monotonicity
      (Instant.succession.saturating.refinement _ _ &upper1)
      &lower2
      &t).
Qed.

End truth. (* before.truth *)

Module falsity. (* before.falsity *)

(* Soundness of [Kleene3.false]. If [before x y] is [Kleene3.false], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* before.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      before x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (Chronon.saturating_successor b < c).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl before in &f.
  ipso
    (Instant.lt.falsity.soundness
      _ _ _ _
      &f
      (Instant.succession.saturating.completion _ _ &upper1)
      &lower2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [before x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* before.falsity.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      before x y = Kleene3.false ->
      before x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | _ vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 _ end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | lower2 _ end.
  simpl before in &f.
  ipso
    (Instant.lt.falsity.monotonicity
      (Instant.succession.saturating.validity _ &vu1)
      &vl2
      (Instant.succession.saturating.refinement _ _ &upper1)
      &lower2
      &f).
Qed.

End falsity. (* before.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* before.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      before
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.lt Chronon.compare (Chronon.saturating_successor b) c).
Proof.
  intros a b c d.
  ipso (Instant.lt.determinate (Chronon.saturating_successor &b) &c).
Qed.

End before. (* before *)

Module meets. (* meets *)

Module truth. (* meets.truth *)

(* Soundness of [Kleene3.true]. If [meets x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y] the end of [x] precedes the
 * start of [y], and the start of [y] does not exceed the saturating
 * successor of the end of [x].
 *)
(* meets.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      b < c /\ c <= Chronon.saturating_successor b.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl meets in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.lt.truth.soundness _ _ _ _ &t1 &upper1 &lower2),
      (Instant.le.truth.soundness
        _ _ _ _
        &t2
        &lower2
        (Instant.succession.saturating.completion _ _ &upper1))).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [meets x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* meets.truth.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      meets x y = Kleene3.true ->
      meets x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | lower2 _ end.
  simpl meets in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.lt.truth.monotonicity &upper1 &lower2 &t1),
        (Instant.le.truth.monotonicity
          &lower2
          (Instant.succession.saturating.refinement _ _ &upper1)
          &t2))).
Qed.

End truth. (* meets.truth *)

Module falsity. (* meets.falsity *)

(* Soundness of [Kleene3.false]. If [meets x y] is [Kleene3.false], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* meets.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (b < c /\ c <= Chronon.saturating_successor b).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | _ upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 _ end.
  simpl meets in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f1 &upper1 &lower2 &p1).
  - ipso
      (Instant.le.falsity.soundness
        _ _ _ _
        &f2
        &lower2
        (Instant.succession.saturating.completion _ _ &upper1)
        &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [meets x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* meets.falsity.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      meets x y = Kleene3.false ->
      meets x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | _ vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 _ end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | _ upper1 end.
  match &r2 with | lower2 _ end.
  simpl meets in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.upper_end &x') (Interval.lower_end &y'))
          (Instant.le
            (Interval.lower_end &y')
            (Instant.saturating_successor (Interval.upper_end &x')))),
        (disjoin (Instant.lt.falsity.monotonicity &vu1 &vl2 &upper1 &lower2 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.upper_end &x') (Interval.lower_end &y'))
          (Instant.le
            (Interval.lower_end &y')
            (Instant.saturating_successor (Interval.upper_end &x')))),
        (disjoin
          _,
          (Instant.le.falsity.monotonicity
            &vl2
            (Instant.succession.saturating.validity _ &vu1)
            &lower2
            (Instant.succession.saturating.refinement _ _ &upper1)
            &f2))).
Qed.

End falsity. (* meets.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* meets.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      meets
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.lt Chronon.compare b c
           && Comparable.le Chronon.compare c (Chronon.saturating_successor b))%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.lt Chronon.compare &b &c)
      (Comparable.le Chronon.compare &c (Chronon.saturating_successor &b)))
    in |- *.
  leibniz <- (Instant.lt.determinate &b &c) in |- *.
  leibniz <- (Instant.le.determinate &c (Chronon.saturating_successor &b)) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End meets. (* meets *)

Module overlaps. (* overlaps *)

Module truth. (* overlaps.truth *)

(* Soundness of [Kleene3.true]. If [overlaps x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y], [x] starts before [y], [y]
 * starts no later than [x] ends, and [x] ends before [y].
 *)
(* overlaps.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      (a < c /\ c <= b) /\ b < d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl overlaps in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t12 t3 end.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t12) with | t1 t2 end.
  ipso
    (conjoin
      (conjoin
        (Instant.lt.truth.soundness _ _ _ _ &t1 &lower1 &lower2),
        (Instant.le.truth.soundness _ _ _ _ &t2 &lower2 &upper1)),
      (Instant.lt.truth.soundness _ _ _ _ &t3 &upper1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [overlaps x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* overlaps.truth.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      overlaps x y = Kleene3.true ->
      overlaps x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl overlaps in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t12 t3 end.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t12) with | t1 t2 end.
  let proof inner :=
    modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.lt.truth.monotonicity &lower1 &lower2 &t1),
        (Instant.le.truth.monotonicity &lower2 &upper1 &t2)).
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin &inner, (Instant.lt.truth.monotonicity &upper1 &upper2 &t3))).
Qed.

End truth. (* overlaps.truth *)

Module falsity. (* overlaps.falsity *)

(* Soundness of [Kleene3.false]. If [overlaps x y] is [Kleene3.false], then
 * the condition fails in every world of [x] and every world of [y].
 *)
(* overlaps.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ ((a < c /\ c <= b) /\ b < d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl overlaps in &f.
  simpl (~ _) in |- *.
  intro all.
  match &all with | p12 p3 end.
  match &p12 with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f12 | f3 end.
  - match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f12) with | f1 | f2 end.
    + ipso (Instant.lt.falsity.soundness _ _ _ _ &f1 &lower1 &lower2 &p1).
    + ipso (Instant.le.falsity.soundness _ _ _ _ &f2 &lower2 &upper1 &p2).
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f3 &upper1 &upper2 &p3).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [overlaps x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* overlaps.falsity.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      overlaps x y = Kleene3.false ->
      overlaps x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl overlaps in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f12 | f3 end.
  - lemma inner
      : Kleene3.and
          (Instant.lt (Interval.lower_end x') (Interval.lower_end y'))
          (Instant.le (Interval.lower_end y') (Interval.upper_end x'))
        = Kleene3.false.
    {
      match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f12) with
      | f1
      | f2
      end.
      - ipso
          (modus aequans
            (Kleene3.conjunction.falsity.specification
              (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
              (Instant.le (Interval.lower_end &y') (Interval.upper_end &x'))),
            (disjoin (Instant.lt.falsity.monotonicity &vl1 &vl2 &lower1 &lower2 &f1), _)).
      - ipso
          (modus aequans
            (Kleene3.conjunction.falsity.specification
              (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
              (Instant.le (Interval.lower_end &y') (Interval.upper_end &x'))),
            (disjoin _, (Instant.le.falsity.monotonicity &vl2 &vu1 &lower2 &upper1 &f2))).
    }
    ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Kleene3.and
            (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
            (Instant.le (Interval.lower_end &y') (Interval.upper_end &x')))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin &inner, _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Kleene3.and
            (Instant.lt (Interval.lower_end &x') (Interval.lower_end &y'))
            (Instant.le (Interval.lower_end &y') (Interval.upper_end &x')))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.lt.falsity.monotonicity &vu1 &vu2 &upper1 &upper2 &f3))).
Qed.

End falsity. (* overlaps.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* overlaps.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      overlaps
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          ((Comparable.lt Chronon.compare a c && Comparable.le Chronon.compare c b)
           && Comparable.lt Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.lt Chronon.compare &a &c && Comparable.le Chronon.compare &c &b)%bool
      (Comparable.lt Chronon.compare &b &d))
    in |- *.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.lt Chronon.compare &a &c)
      (Comparable.le Chronon.compare &c &b))
    in |- *.
  leibniz <- (Instant.lt.determinate &a &c) in |- *.
  leibniz <- (Instant.le.determinate &c &b) in |- *.
  leibniz <- (Instant.lt.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End overlaps. (* overlaps *)

Module starts. (* starts *)

Module truth. (* starts.truth *)

(* Soundness of [Kleene3.true]. If [starts x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y] both intervals start at the same
 * chronon and [x] ends before [y].
 *)
(* starts.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      starts x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      a = c /\ b < d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl starts in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.eq.truth.soundness _ _ _ _ &t1 &lower1 &lower2),
      (Instant.lt.truth.soundness _ _ _ _ &t2 &upper1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [starts x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* starts.truth.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      starts x y = Kleene3.true ->
      starts x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl starts in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.eq.truth.monotonicity &lower1 &lower2 &t1),
        (Instant.lt.truth.monotonicity &upper1 &upper2 &t2))).
Qed.

End truth. (* starts.truth *)

Module falsity. (* starts.falsity *)

(* Soundness of [Kleene3.false]. If [starts x y] is [Kleene3.false], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* starts.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      starts x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (a = c /\ b < d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl starts in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.eq.falsity.soundness _ _ _ _ &f1 &lower1 &lower2 &p1).
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f2 &upper1 &upper2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [starts x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* starts.falsity.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      starts x y = Kleene3.false ->
      starts x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl starts in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.eq (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.eq.falsity.monotonicity &vl1 &vl2 &lower1 &lower2 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.eq (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.lt.falsity.monotonicity &vu1 &vu2 &upper1 &upper2 &f2))).
Qed.

End falsity. (* starts.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* starts.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      starts
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.eq Chronon.compare a c && Comparable.lt Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.eq Chronon.compare &a &c)
      (Comparable.lt Chronon.compare &b &d))
    in |- *.
  leibniz <- (Instant.eq.determinate &a &c) in |- *.
  leibniz <- (Instant.lt.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End starts. (* starts *)

Module during. (* during *)

Module truth. (* during.truth *)

(* Soundness of [Kleene3.true]. If [during x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y], [x] starts after [y] and ends
 * before [y].
 *)
(* during.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      during x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      c < a /\ b < d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl during in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.lt.truth.soundness _ _ _ _ &t1 &lower2 &lower1),
      (Instant.lt.truth.soundness _ _ _ _ &t2 &upper1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [during x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* during.truth.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      during x y = Kleene3.true ->
      during x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl during in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.lt.truth.monotonicity &lower2 &lower1 &t1),
        (Instant.lt.truth.monotonicity &upper1 &upper2 &t2))).
Qed.

End truth. (* during.truth *)

Module falsity. (* during.falsity *)

(* Soundness of [Kleene3.false]. If [during x y] is [Kleene3.false], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* during.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      during x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (c < a /\ b < d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl during in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f1 &lower2 &lower1 &p1).
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f2 &upper1 &upper2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [during x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* during.falsity.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      during x y = Kleene3.false ->
      during x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl during in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.lower_end &y') (Interval.lower_end &x'))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.lt.falsity.monotonicity &vl2 &vl1 &lower2 &lower1 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.lower_end &y') (Interval.lower_end &x'))
          (Instant.lt (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.lt.falsity.monotonicity &vu1 &vu2 &upper1 &upper2 &f2))).
Qed.

End falsity. (* during.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* during.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      during
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.lt Chronon.compare c a && Comparable.lt Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.lt Chronon.compare &c &a)
      (Comparable.lt Chronon.compare &b &d))
    in |- *.
  leibniz <- (Instant.lt.determinate &c &a) in |- *.
  leibniz <- (Instant.lt.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End during. (* during *)

Module finishes. (* finishes *)

Module truth. (* finishes.truth *)

(* Soundness of [Kleene3.true]. If [finishes x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y], [x] starts after [y] and both
 * intervals end at the same chronon.
 *)
(* finishes.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      finishes x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      c < a /\ b = d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl finishes in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.lt.truth.soundness _ _ _ _ &t1 &lower2 &lower1),
      (Instant.eq.truth.soundness _ _ _ _ &t2 &upper1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [finishes x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* finishes.truth.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      finishes x y = Kleene3.true ->
      finishes x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl finishes in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.lt.truth.monotonicity &lower2 &lower1 &t1),
        (Instant.eq.truth.monotonicity &upper1 &upper2 &t2))).
Qed.

End truth. (* finishes.truth *)

Module falsity. (* finishes.falsity *)

(* Soundness of [Kleene3.false]. If [finishes x y] is [Kleene3.false], then
 * the condition fails in every world of [x] and every world of [y].
 *)
(* finishes.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      finishes x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (c < a /\ b = d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl finishes in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.lt.falsity.soundness _ _ _ _ &f1 &lower2 &lower1 &p1).
  - ipso (Instant.eq.falsity.soundness _ _ _ _ &f2 &upper1 &upper2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [finishes x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* finishes.falsity.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      finishes x y = Kleene3.false ->
      finishes x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl finishes in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.lower_end &y') (Interval.lower_end &x'))
          (Instant.eq (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.lt.falsity.monotonicity &vl2 &vl1 &lower2 &lower1 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.lt (Interval.lower_end &y') (Interval.lower_end &x'))
          (Instant.eq (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.eq.falsity.monotonicity &vu1 &vu2 &upper1 &upper2 &f2))).
Qed.

End falsity. (* finishes.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* finishes.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      finishes
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.lt Chronon.compare c a && Comparable.eq Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.lt Chronon.compare &c &a)
      (Comparable.eq Chronon.compare &b &d))
    in |- *.
  leibniz <- (Instant.lt.determinate &c &a) in |- *.
  leibniz <- (Instant.eq.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End finishes. (* finishes *)

Module equals. (* equals *)

Module truth. (* equals.truth *)

(* Soundness of [Kleene3.true]. If [equals x y] is [Kleene3.true], then in
 * every world of [x] and every world of [y] both intervals start at the same
 * chronon and end at the same chronon.
 *)
(* equals.truth.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      equals x y = Kleene3.true ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      a = c /\ b = d.
Proof.
  intros x y a b c d t w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl equals in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (conjoin
      (Instant.eq.truth.soundness _ _ _ _ &t1 &lower1 &lower2),
      (Instant.eq.truth.soundness _ _ _ _ &t2 &upper1 &upper2)).
Qed.

(* Monotonicity of [Kleene3.true] under refinement. If [equals x y] is
 * [Kleene3.true], it remains so when each interval is replaced by a
 * refinement of it. No validity is assumed.
 *)
(* equals.truth.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      equals x y = Kleene3.true ->
      equals x' y' = Kleene3.true.
Proof.
  intros x y x' y' r1 r2 t.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl equals in &t.
  match (modus aequans (Kleene3.conjunction.truth.specification _ _), &t) with | t1 t2 end.
  ipso
    (modus aequans
      (Kleene3.conjunction.truth.specification _ _),
      (conjoin
        (Instant.eq.truth.monotonicity &lower1 &lower2 &t1),
        (Instant.eq.truth.monotonicity &upper1 &upper2 &t2))).
Qed.

End truth. (* equals.truth *)

Module falsity. (* equals.falsity *)

(* Soundness of [Kleene3.false]. If [equals x y] is [Kleene3.false], then the
 * condition fails in every world of [x] and every world of [y].
 *)
(* equals.falsity.soundness *)
Theorem soundness
  : forall (x : Interval) (y : Interval)
           (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      equals x y = Kleene3.false ->
      Interval.Completion x a b ->
      Interval.Completion y c d ->
      ~ (a = c /\ b = d).
Proof.
  intros x y a b c d f w1 w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | ends1 _ end.
  match &ends1 with | lower1 upper1 end.
  match &w2 with | ends2 _ end.
  match &ends2 with | lower2 upper2 end.
  simpl equals in &f.
  simpl (~ _) in |- *.
  intro both.
  match &both with | p1 p2 end.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso (Instant.eq.falsity.soundness _ _ _ _ &f1 &lower1 &lower2 &p1).
  - ipso (Instant.eq.falsity.soundness _ _ _ _ &f2 &upper1 &upper2 &p2).
Qed.

(* Monotonicity of [Kleene3.false] under refinement. If [equals x y] is
 * [Kleene3.false], it remains so when each interval is replaced by a valid
 * refinement of it.
 *)
(* equals.falsity.monotonicity *)
Theorem monotonicity
  : forall {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      equals x y = Kleene3.false ->
      equals x' y' = Kleene3.false.
Proof.
  intros x y x' y' v1 v2 r1 r2 f.
  match (Interval.validity.ends &x' &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y' &v2) with | vl2 vu2 end.
  simpl Interval.Refines in &r1, &r2.
  match &r1 with | lower1 upper1 end.
  match &r2 with | lower2 upper2 end.
  simpl equals in &f.
  match (modus aequans (Kleene3.conjunction.falsity.specification _ _), &f) with | f1 | f2 end.
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.eq (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.eq (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin (Instant.eq.falsity.monotonicity &vl1 &vl2 &lower1 &lower2 &f1), _)).
  - ipso
      (modus aequans
        (Kleene3.conjunction.falsity.specification
          (Instant.eq (Interval.lower_end &x') (Interval.lower_end &y'))
          (Instant.eq (Interval.upper_end &x') (Interval.upper_end &y'))),
        (disjoin _, (Instant.eq.falsity.monotonicity &vu1 &vu2 &upper1 &upper2 &f2))).
Qed.

End falsity. (* equals.falsity *)

(* Exactness on determinate ends. For two intervals whose ends are single
 * chronons the result is two-valued and coincides with the classical
 * relation on [a, b] and [c, d].
 *)
(* equals.determinate *)
Theorem determinate
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      equals
        (Interval.determinate a b)
        (Interval.determinate c d)
      = Kleene3.from_bool
          (Comparable.eq Chronon.compare a c && Comparable.eq Chronon.compare b d)%bool.
Proof.
  intros a b c d.
  leibniz
    (Kleene3.conversion.conjunction
      (Comparable.eq Chronon.compare &a &c)
      (Comparable.eq Chronon.compare &b &d))
    in |- *.
  leibniz <- (Instant.eq.determinate &a &c) in |- *.
  leibniz <- (Instant.eq.determinate &b &d) in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* Symmetry. The relation is its own converse: the result does not depend on
 * the order of the two intervals.
 *)
(* equals.symmetry *)
Theorem symmetry : forall (x : Interval) (y : Interval) . equals x y = equals y x.
Proof.
  intros x y.
  lemma direct
    : Kleene3.and
        (Instant.eq (Interval.lower_end x) (Interval.lower_end y))
        (Instant.eq (Interval.upper_end x) (Interval.upper_end y))
      = Kleene3.and
          (Instant.eq (Interval.lower_end y) (Interval.lower_end x))
          (Instant.eq (Interval.upper_end y) (Interval.upper_end x)).
  {
    leibniz (Instant.eq.symmetry (Interval.lower_end &x) (Interval.lower_end &y)) in |- *.
    leibniz (Instant.eq.symmetry (Interval.upper_end &x) (Interval.upper_end &y)) in |- *.
    quod idem est.
  }
  ipso &direct.
Qed.

End equals. (* equals *)

(* The 13 relations as values, so that a law can speak of all of them and a
 * relation can be the result of a function.
 *)
Module Relation. (* Relation *)

Local Open Scope jw_bin0_scope.
Local Open Scope jw_bin_decimal_scope.

(* The seven relations, then their converses in the same order; [Equals] is
 * its own converse.
 *)
Inductive T : Type :=
  | Before       : T
  | Meets        : T
  | Overlaps     : T
  | Starts       : T
  | During       : T
  | Finishes     : T
  | Equals       : T
  | After        : T
  | MetBy        : T
  | OverlappedBy : T
  | StartedBy    : T
  | Contains     : T
  | FinishedBy   : T.

(* The relation that holds from the second interval to the first. *)
(* [Relation -> Relation] *)
Definition converse := fun (r : T) .
  match r with
  | Before       => After
  | Meets        => MetBy
  | Overlaps     => OverlappedBy
  | Starts       => StartedBy
  | During       => Contains
  | Finishes     => FinishedBy
  | Equals       => Equals
  | After        => Before
  | MetBy        => Meets
  | OverlappedBy => Overlaps
  | StartedBy    => Starts
  | Contains     => During
  | FinishedBy   => Finishes
  end.

(* The place of a relation in the order of the ctors, [Before] being 0. *)
(* [Relation -> Bin0] *)
Definition to_b0 := fun (r : T) .
  match r with
  | Before       => Bin0.Zero
  | Meets        => Bin0.Positive 1
  | Overlaps     => Bin0.Positive 2
  | Starts       => Bin0.Positive 3
  | During       => Bin0.Positive 4
  | Finishes     => Bin0.Positive 5
  | Equals       => Bin0.Positive 6
  | After        => Bin0.Positive 7
  | MetBy        => Bin0.Positive 8
  | OverlappedBy => Bin0.Positive 9
  | StartedBy    => Bin0.Positive 10
  | Contains     => Bin0.Positive 11
  | FinishedBy   => Bin0.Positive 12
  end.

(* [Bin0 -> Option Relation] *)
Definition from_b0 := fun (n : Bin0) .
  match n with
  | Bin0.Zero        => Some Before
  | Bin0.Positive 1  => Some Meets
  | Bin0.Positive 2  => Some Overlaps
  | Bin0.Positive 3  => Some Starts
  | Bin0.Positive 4  => Some During
  | Bin0.Positive 5  => Some Finishes
  | Bin0.Positive 6  => Some Equals
  | Bin0.Positive 7  => Some After
  | Bin0.Positive 8  => Some MetBy
  | Bin0.Positive 9  => Some OverlappedBy
  | Bin0.Positive 10 => Some StartedBy
  | Bin0.Positive 11 => Some Contains
  | Bin0.Positive 12 => Some FinishedBy
  | _                => None
  end.

(* Two relations are the same when their places are. *)
(* [Relation -> Relation -> Bool] *)
Definition is_equal := fun (r1 : T) (r2 : T) .
  Comparable.eq Bin0.compare (to_b0 r1) (to_b0 r2).

Module converse. (* converse *)

(* converse.involution *)
Theorem involution : forall (r : T) . converse (converse r) = r.
Proof.
  intro r.
  match &r with | | | | | | | | | | | | | end; ipso (Identity.reflexivity _).
Qed.

End converse. (* converse *)

Module conversion. (* conversion *)

(* conversion.retraction *)
Theorem retraction : forall (r : T) . from_b0 (to_b0 r) = Some r.
Proof.
  intro r.
  match &r with | | | | | | | | | | | | | end; ipso (Identity.reflexivity _).
Qed.

(* A place names one relation: [from_b0] gives it back. *)
(* conversion.injectivity *)
Theorem injectivity
  : forall {r1 : T} {r2 : T} . to_b0 r1 = to_b0 r2 -> r1 = r2.
Proof.
  intros r1 r2 e.
  let proof f := congru from_b0, &e.
  leibniz (retraction &r1), (retraction &r2) in &f.
  ipso (Option.some.injectivity &f).
Qed.

End conversion. (* conversion *)

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (r1 : T) (r2 : T) . is_equal r1 r2 = true <-> r1 = r2.
Proof.
  intros r1 r2.
  simpl is_equal in |- *.
  divide et impera.
  - intro h.
    let proof e :=
      modus aequans
        (Comparable.comparison.equality.reflection (to_b0 &r1) (to_b0 &r2)),
        &h.
    ipso (conversion.injectivity &e).
  - intro e.
    leibniz &e in |- *.
    ipso
      (modus aequans
        (Comparable.comparison.equality.reflection (to_b0 &r2) (to_b0 &r2)),
        (refl (to_b0 &r2))).
Qed.

End equality. (* equality *)

End Relation. (* Relation *)

Abbreviation Relation := Relation.T.

(* Whether the relation that [r] names holds from [x] to [y]. *)
(* [Relation -> Interval -> Interval -> Kleene3] *)
Definition holds := fun (r : Relation) (x : Interval) (y : Interval) .
  match r with
  | Relation.Before       => before x y
  | Relation.Meets        => meets x y
  | Relation.Overlaps     => overlaps x y
  | Relation.Starts       => starts x y
  | Relation.During       => during x y
  | Relation.Finishes     => finishes x y
  | Relation.Equals       => equals x y
  | Relation.After        => after x y
  | Relation.MetBy        => met_by x y
  | Relation.OverlappedBy => overlapped_by x y
  | Relation.StartedBy    => started_by x y
  | Relation.Contains     => contains x y
  | Relation.FinishedBy   => finished_by x y
  end.

(* Between [a, b] and [c, d] every relation is decided by six comparisons:
 * [a] with [c], [b] with [d], [b] with [c], [d] with [a], the step of [b]
 * with [c], and the step of [d] with [a]. The functions below work on the
 * six outcomes, in that order, so that a law about all 13 relations is a
 * finite check.
 *)

(* The tests of [Comparable], on the outcome of a comparison. *)
(* [Comparison -> Bool] *)
Definition is_lt := fun (p : Comparison) .
  match p with
  | Comparison.Lt => true
  | Comparison.Eq => false
  | Comparison.Gt => false
  end.

(* [Comparison -> Bool] *)
Definition is_le := fun (p : Comparison) .
  match p with
  | Comparison.Lt => true
  | Comparison.Eq => true
  | Comparison.Gt => false
  end.

(* [Comparison -> Bool] *)
Definition is_eq := fun (p : Comparison) .
  match p with
  | Comparison.Lt => false
  | Comparison.Eq => true
  | Comparison.Gt => false
  end.

(* Whether [r] holds, from the six outcomes. A comparison in the other
 * direction is the transposed outcome.
 *)
(* [Relation -> Comparison -> Comparison -> Comparison -> Comparison -> Comparison -> Comparison -> Bool] *)
Definition comparison_test :=
  fun (r : Relation)
      (p1 : Comparison) (p2 : Comparison) (p3 : Comparison)
      (p4 : Comparison) (p5 : Comparison) (p6 : Comparison) .
  match r with
  | Relation.Before       => is_lt p5
  | Relation.Meets        => (is_lt p3 && is_le (Comparison.transpose p5))%bool
  | Relation.Overlaps     =>
      ((is_lt p1 && is_le (Comparison.transpose p3)) && is_lt p2)%bool
  | Relation.Starts       => (is_eq p1 && is_lt p2)%bool
  | Relation.During       => (is_lt (Comparison.transpose p1) && is_lt p2)%bool
  | Relation.Finishes     => (is_lt (Comparison.transpose p1) && is_eq p2)%bool
  | Relation.Equals       => (is_eq p1 && is_eq p2)%bool
  | Relation.After        => is_lt p6
  | Relation.MetBy        => (is_lt p4 && is_le (Comparison.transpose p6))%bool
  | Relation.OverlappedBy =>
      ((is_lt (Comparison.transpose p1) && is_le (Comparison.transpose p4))
       && is_lt (Comparison.transpose p2))%bool
  | Relation.StartedBy    =>
      (is_eq (Comparison.transpose p1) && is_lt (Comparison.transpose p2))%bool
  | Relation.Contains     => (is_lt p1 && is_lt (Comparison.transpose p2))%bool
  | Relation.FinishedBy   => (is_lt p1 && is_eq (Comparison.transpose p2))%bool
  end.

(* The relation that the six outcomes name. The comparison of the lower ends
 * and that of the upper ends decide it, except where both say [Lt] or both
 * say [Gt]: there the intervals may be apart, adjacent or overlapping.
 *)
(* [Comparison -> Comparison -> Comparison -> Comparison -> Comparison -> Comparison -> Relation] *)
Definition comparison_classification :=
  fun (p1 : Comparison) (p2 : Comparison) (p3 : Comparison)
      (p4 : Comparison) (p5 : Comparison) (p6 : Comparison) .
  match p1 with
  | Comparison.Lt =>
      match p2 with
      | Comparison.Lt =>
          match p3 with
          | Comparison.Lt =>
              match p5 with
              | Comparison.Lt => Relation.Before
              | Comparison.Eq | Comparison.Gt => Relation.Meets
              end
          | Comparison.Eq | Comparison.Gt => Relation.Overlaps
          end
      | Comparison.Eq => Relation.FinishedBy
      | Comparison.Gt => Relation.Contains
      end
  | Comparison.Eq =>
      match p2 with
      | Comparison.Lt => Relation.Starts
      | Comparison.Eq => Relation.Equals
      | Comparison.Gt => Relation.StartedBy
      end
  | Comparison.Gt =>
      match p2 with
      | Comparison.Lt => Relation.During
      | Comparison.Eq => Relation.Finishes
      | Comparison.Gt =>
          match p4 with
          | Comparison.Lt =>
              match p6 with
              | Comparison.Lt => Relation.After
              | Comparison.Eq | Comparison.Gt => Relation.MetBy
              end
          | Comparison.Eq | Comparison.Gt => Relation.OverlappedBy
          end
      end
  end.

(* Six facts that the outcomes of two intervals with [a <= b] and [c <= d]
 * always satisfy, each of the form "this is not [Lt], so that is not [Lt]":
 * [c <= b] gives [c <= step b]; [a <= d] gives [a <= step d]; [c <= a]
 * gives [c <= b]; [d <= b] gives [c <= b]; [a <= c] gives [a <= d];
 * [b <= d] gives [a <= d]. They are all that the 13 relations need to
 * exclude each other.
 *)
(* [Comparison -> Comparison -> Comparison -> Comparison -> Comparison -> Comparison -> Bool] *)
Definition is_feasible :=
  fun (p1 : Comparison) (p2 : Comparison) (p3 : Comparison)
      (p4 : Comparison) (p5 : Comparison) (p6 : Comparison) .
  ((((is_lt p3 || Bool.negate (is_lt p5)) && (is_lt p4 || Bool.negate (is_lt p6)))
    && ((is_lt p1 || Bool.negate (is_lt p3)) && (is_lt p2 || Bool.negate (is_lt p3))))
   && ((is_lt (Comparison.transpose p1) || Bool.negate (is_lt p4))
       && (is_lt (Comparison.transpose p2) || Bool.negate (is_lt p4))))%bool.

(* The relation between [a, b] and [c, d]. *)
(* [Chronon -> Chronon -> Chronon -> Chronon -> Relation] *)
Definition classification :=
  fun (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
  comparison_classification
    (Chronon.compare a c)
    (Chronon.compare b d)
    (Chronon.compare b c)
    (Chronon.compare d a)
    (Chronon.compare (Chronon.saturating_successor b) c)
    (Chronon.compare (Chronon.saturating_successor d) a).

Module transposition. (* transposition *)

(* A test on two chronons in the other direction is the test on the
 * transposed outcome.
 *)
(* transposition.lt *)
Theorem lt
  : forall (m : Chronon) (n : Chronon) .
      Comparable.lt Chronon.compare n m
      = is_lt (Comparison.transpose (Chronon.compare m n)).
Proof.
  intros m n.
  lemma direct
    : is_lt (Chronon.compare n m) = is_lt (Comparison.transpose (Chronon.compare m n)).
  {
    leibniz (Chronon.comparison.antisymmetry &n &m) in |- *.
    quod idem est.
  }
  ipso &direct.
Qed.

(* transposition.le *)
Theorem le
  : forall (m : Chronon) (n : Chronon) .
      Comparable.le Chronon.compare n m
      = is_le (Comparison.transpose (Chronon.compare m n)).
Proof.
  intros m n.
  lemma direct
    : is_le (Chronon.compare n m) = is_le (Comparison.transpose (Chronon.compare m n)).
  {
    leibniz (Chronon.comparison.antisymmetry &n &m) in |- *.
    quod idem est.
  }
  ipso &direct.
Qed.

(* transposition.eq *)
Theorem eq
  : forall (m : Chronon) (n : Chronon) .
      Comparable.eq Chronon.compare n m
      = is_eq (Comparison.transpose (Chronon.compare m n)).
Proof.
  intros m n.
  lemma direct
    : is_eq (Chronon.compare n m) = is_eq (Comparison.transpose (Chronon.compare m n)).
  {
    leibniz (Chronon.comparison.antisymmetry &n &m) in |- *.
    quod idem est.
  }
  ipso &direct.
Qed.

End transposition. (* transposition *)

Module comparison. (* comparison *)

(* Among feasible outcomes, a relation holds exactly when it is the one they
 * name. The statement is one Boolean equation, so each of the 729
 * combinations of outcomes, for each of the 13 relations, is settled by
 * computation.
 *)
(* comparison.agreement *)
Theorem agreement
  : forall (r : Relation)
           (p1 : Comparison) (p2 : Comparison) (p3 : Comparison)
           (p4 : Comparison) (p5 : Comparison) (p6 : Comparison) .
      (is_feasible p1 p2 p3 p4 p5 p6
       && (comparison_test r p1 p2 p3 p4 p5 p6
           ^^ Relation.is_equal r (comparison_classification p1 p2 p3 p4 p5 p6)))%bool
      = false.
Proof.
  intros r p1 p2 p3 p4 p5 p6.
  match &r with | | | | | | | | | | | | | end;
    match &p1 with | | | end;
    match &p2 with | | | end;
    match &p3 with | | | end;
    match &p4 with | | | end;
    match &p5 with | | | end;
    match &p6 with | | | end;
    ipso (Identity.reflexivity _).
Qed.

(* The outcomes of two intervals whose ends are in order are feasible. *)
(* comparison.feasibility *)
Theorem feasibility
  : forall (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      a <= b ->
      c <= d ->
      is_feasible
        (Chronon.compare a c)
        (Chronon.compare b d)
        (Chronon.compare b c)
        (Chronon.compare d a)
        (Chronon.compare (Chronon.saturating_successor b) c)
        (Chronon.compare (Chronon.saturating_successor d) a)
      = true.
Proof.
  intros a b c d ab cd.
  lemma implication
    : forall (u : Bool) (v : Bool) .
        (u = false -> v = false) -> (u || Bool.negate v)%bool = true.
  {
    intros u v.
    match &u with | | end.
    - intro h.
      ipso (Identity.reflexivity _).
    - intro h.
      leibniz (&h (refl false)) in |- *.
      ipso (Identity.reflexivity _).
  }
  lemma conjunction
    : forall (u : Bool) (v : Bool) . u = true -> v = true -> (u && v)%bool = true.
  {
    intros u v e1 e2.
    leibniz &e1, &e2 in |- *.
    ipso (Identity.reflexivity _).
  }
  lemma g1
    : Comparable.lt Chronon.compare b c = false ->
      Comparable.lt Chronon.compare (Chronon.saturating_successor b) c = false.
  {
    intro h.
    let proof o := modus aequans (Comparable.order.strict.refutation &b &c), &h.
    ipso
      (modus aequans
        (Comparable.order.strict.refutation (Chronon.saturating_successor &b) &c),
        (Comparable.order.transitivity
          _ _ _
          &o
          (Chronon.succession.saturating.extensivity &b))).
  }
  lemma g2
    : Comparable.lt Chronon.compare d a = false ->
      Comparable.lt Chronon.compare (Chronon.saturating_successor d) a = false.
  {
    intro h.
    let proof o := modus aequans (Comparable.order.strict.refutation &d &a), &h.
    ipso
      (modus aequans
        (Comparable.order.strict.refutation (Chronon.saturating_successor &d) &a),
        (Comparable.order.transitivity
          _ _ _
          &o
          (Chronon.succession.saturating.extensivity &d))).
  }
  lemma g3
    : Comparable.lt Chronon.compare a c = false ->
      Comparable.lt Chronon.compare b c = false.
  {
    intro h.
    let proof o := modus aequans (Comparable.order.strict.refutation &a &c), &h.
    ipso
      (modus aequans
        (Comparable.order.strict.refutation &b &c),
        (Comparable.order.transitivity _ _ _ &o &ab)).
  }
  lemma g4
    : Comparable.lt Chronon.compare b d = false ->
      Comparable.lt Chronon.compare b c = false.
  {
    intro h.
    let proof o := modus aequans (Comparable.order.strict.refutation &b &d), &h.
    ipso
      (modus aequans
        (Comparable.order.strict.refutation &b &c),
        (Comparable.order.transitivity _ _ _ &cd &o)).
  }
  lemma g5
    : is_lt (Comparison.transpose (Chronon.compare a c)) = false ->
      Comparable.lt Chronon.compare d a = false.
  {
    intro h.
    leibniz <- (transposition.lt &a &c) in &h.
    let proof o := modus aequans (Comparable.order.strict.refutation &c &a), &h.
    ipso
      (modus aequans
        (Comparable.order.strict.refutation &d &a),
        (Comparable.order.transitivity _ _ _ &o &cd)).
  }
  lemma g6
    : is_lt (Comparison.transpose (Chronon.compare b d)) = false ->
      Comparable.lt Chronon.compare d a = false.
  {
    intro h.
    leibniz <- (transposition.lt &b &d) in &h.
    let proof o := modus aequans (Comparable.order.strict.refutation &d &b), &h.
    ipso
      (modus aequans
        (Comparable.order.strict.refutation &d &a),
        (Comparable.order.transitivity _ _ _ &ab &o)).
  }
  ipso
    (&conjunction
      _ _
      (&conjunction
        _ _
        (&conjunction _ _ (&implication _ _ &g1) (&implication _ _ &g2))
        (&conjunction _ _ (&implication _ _ &g3) (&implication _ _ &g4)))
      (&conjunction _ _ (&implication _ _ &g5) (&implication _ _ &g6))).
Qed.

(* On determinate ends the result of a relation is its test on the six
 * outcomes.
 *)
(* comparison.evaluation *)
Theorem evaluation
  : forall (r : Relation) (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      holds r (Interval.determinate a b) (Interval.determinate c d)
      = Kleene3.from_bool
          (comparison_test
            r
            (Chronon.compare a c)
            (Chronon.compare b d)
            (Chronon.compare b c)
            (Chronon.compare d a)
            (Chronon.compare (Chronon.saturating_successor b) c)
            (Chronon.compare (Chronon.saturating_successor d) a)).
Proof.
  intros r a b c d.
  match &r with | | | | | | | | | | | | | end.
  - ipso (before.determinate &a &b &c &d).
  - let proof e := meets.determinate &a &b &c &d.
    leibniz (transposition.le (Chronon.saturating_successor &b) &c) in &e.
    ipso &e.
  - let proof e := overlaps.determinate &a &b &c &d.
    leibniz (transposition.le &b &c) in &e.
    ipso &e.
  - ipso (starts.determinate &a &b &c &d).
  - let proof e := during.determinate &a &b &c &d.
    leibniz (transposition.lt &a &c) in &e.
    ipso &e.
  - let proof e := finishes.determinate &a &b &c &d.
    leibniz (transposition.lt &a &c) in &e.
    ipso &e.
  - ipso (equals.determinate &a &b &c &d).
  - ipso (before.determinate &c &d &a &b).
  - let proof e := meets.determinate &c &d &a &b.
    leibniz (transposition.le (Chronon.saturating_successor &d) &a) in &e.
    ipso &e.
  - let proof e := overlaps.determinate &c &d &a &b.
    leibniz (transposition.lt &a &c) in &e.
    leibniz (transposition.le &d &a) in &e.
    leibniz (transposition.lt &b &d) in &e.
    ipso &e.
  - let proof e := starts.determinate &c &d &a &b.
    leibniz (transposition.eq &a &c) in &e.
    leibniz (transposition.lt &b &d) in &e.
    ipso &e.
  - let proof e := during.determinate &c &d &a &b.
    leibniz (transposition.lt &b &d) in &e.
    ipso &e.
  - let proof e := finishes.determinate &c &d &a &b.
    leibniz (transposition.eq &b &d) in &e.
    ipso &e.
Qed.

End comparison. (* comparison *)

Module classification. (* classification *)

(* The 13 relations are jointly exhaustive and pairwise disjoint on
 * determinate ends. Between two intervals whose ends are single chronons in
 * order, a relation holds if and only if it is the one that [classification]
 * names; hence exactly one of the 13 holds.
 *)
(* classification.specification *)
Theorem specification
  : forall (r : Relation) (a : Chronon) (b : Chronon) (c : Chronon) (d : Chronon) .
      a <= b ->
      c <= d ->
      (holds r (Interval.determinate a b) (Interval.determinate c d) = Kleene3.true
        <-> r = classification a b c d).
Proof.
  intros r a b c d ab cd.
  lemma coincidence
    : forall (u : Bool) (v : Bool) . (u ^^ v)%bool = false -> u = v.
  {
    intros u v.
    match &u with | | end.
    - match &v with | | end.
      + intro h.
        quod idem est.
      + intro h.
        lemma absurd : true = false.
        {
          ipso &h.
        }
        ex &absurd quodlibet.
    - match &v with | | end.
      + intro h.
        lemma absurd : true = false.
        {
          ipso &h.
        }
        ex &absurd quodlibet.
      + intro h.
        quod idem est.
  }
  let proof k :=
    comparison.agreement
      &r
      (Chronon.compare &a &c)
      (Chronon.compare &b &d)
      (Chronon.compare &b &c)
      (Chronon.compare &d &a)
      (Chronon.compare (Chronon.saturating_successor &b) &c)
      (Chronon.compare (Chronon.saturating_successor &d) &a).
  leibniz (comparison.feasibility &a &b &c &d &ab &cd) in &k.
  lemma agree
    : comparison_test
        r
        (Chronon.compare a c)
        (Chronon.compare b d)
        (Chronon.compare b c)
        (Chronon.compare d a)
        (Chronon.compare (Chronon.saturating_successor b) c)
        (Chronon.compare (Chronon.saturating_successor d) a)
      = Relation.is_equal r (classification a b c d).
  {
    ipso (&coincidence _ _ &k).
  }
  let proof evaluated := comparison.evaluation &r &a &b &c &d.
  divide et impera.
  - intro t.
    leibniz &evaluated in &t.
    let proof tested := modus aequans (Kleene3.conversion.truth.specification _), &t.
    leibniz &agree in &tested.
    ipso
      (modus aequans
        (Relation.equality.reflection &r (classification &a &b &c &d)),
        &tested).
  - intro e.
    leibniz &evaluated in |- *.
    let proof same :=
      modus aequans
        (Relation.equality.reflection &r (classification &a &b &c &d)),
        &e.
    leibniz <- &agree in &same.
    ipso
      (modus aequans
        (Kleene3.conversion.truth.specification
          (comparison_test
            &r
            (Chronon.compare &a &c)
            (Chronon.compare &b &d)
            (Chronon.compare &b &c)
            (Chronon.compare &d &a)
            (Chronon.compare (Chronon.saturating_successor &b) &c)
            (Chronon.compare (Chronon.saturating_successor &d) &a))),
        &same).
Qed.

End classification. (* classification *)

Module holding. (* holding *)

(* The converse of a relation holds from [x] to [y] exactly as the relation
 * holds from [y] to [x].
 *)
(* holding.converse *)
Theorem converse
  : forall (r : Relation) (x : Interval) (y : Interval) .
      holds (Relation.converse r) x y = holds r y x.
Proof.
  intros r x y.
  match &r with | | | | | | | | | | | | | end.
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (equals.symmetry &x &y).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
Qed.

Module truth. (* holding.truth *)

(* Monotonicity of [Kleene3.true] under refinement, for every relation. If
 * [holds r x y] is [Kleene3.true], it remains so when each interval is
 * replaced by a refinement of it. No validity is assumed.
 *)
(* holding.truth.monotonicity *)
Theorem monotonicity
  : forall (r : Relation)
           {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      x [= x' ->
      y [= y' ->
      holds r x y = Kleene3.true ->
      holds r x' y' = Kleene3.true.
Proof.
  intros r x y x' y' r1 r2.
  match &r with | | | | | | | | | | | | | end.
  - intro t.
    ipso (before.truth.monotonicity &r1 &r2 &t).
  - intro t.
    ipso (meets.truth.monotonicity &r1 &r2 &t).
  - intro t.
    ipso (overlaps.truth.monotonicity &r1 &r2 &t).
  - intro t.
    ipso (starts.truth.monotonicity &r1 &r2 &t).
  - intro t.
    ipso (during.truth.monotonicity &r1 &r2 &t).
  - intro t.
    ipso (finishes.truth.monotonicity &r1 &r2 &t).
  - intro t.
    ipso (equals.truth.monotonicity &r1 &r2 &t).
  - intro t.
    ipso (before.truth.monotonicity &r2 &r1 &t).
  - intro t.
    ipso (meets.truth.monotonicity &r2 &r1 &t).
  - intro t.
    ipso (overlaps.truth.monotonicity &r2 &r1 &t).
  - intro t.
    ipso (starts.truth.monotonicity &r2 &r1 &t).
  - intro t.
    ipso (during.truth.monotonicity &r2 &r1 &t).
  - intro t.
    ipso (finishes.truth.monotonicity &r2 &r1 &t).
Qed.

(* Between two valid intervals [holds] is [Kleene3.true] for at most one
 * relation. A world of each interval refines it, so both relations hold
 * between the two worlds, where exactly one does.
 *)
(* holding.truth.uniqueness *)
Theorem uniqueness
  : forall (r1 : Relation) (r2 : Relation) (x : Interval) (y : Interval) .
      Interval.is_valid x = true ->
      Interval.is_valid y = true ->
      holds r1 x y = Kleene3.true ->
      holds r2 x y = Kleene3.true ->
      r1 = r2.
Proof.
  intros r1 r2 x y v1 v2 t1 t2.
  match (Interval.validity.ends &x &v1) with | vl1 vu1 end.
  match (Interval.validity.ends &y &v2) with | vl2 vu2 end.
  match (modus aequans (Interval.validity.specification &x &vl1 &vu1), &v1) with
  | a rest1
  end.
  match &rest1 with | b w1 end.
  match (modus aequans (Interval.validity.specification &y &vl2 &vu2), &v2) with
  | c rest2
  end.
  match &rest2 with | d w2 end.
  let proof n1 := Interval.completion.refinement &x &a &b &w1.
  let proof n2 := Interval.completion.refinement &y &c &d &w2.
  simpl Interval.Completion in &w1, &w2.
  match &w1 with | _ ab end.
  match &w2 with | _ cd end.
  let proof e1 :=
    modus aequans
      (classification.specification &r1 &a &b &c &d &ab &cd),
      (monotonicity &r1 &n1 &n2 &t1).
  let proof e2 :=
    modus aequans
      (classification.specification &r2 &a &b &c &d &ab &cd),
      (monotonicity &r2 &n1 &n2 &t2).
  leibniz &e1, &e2 in |- *.
  quod idem est.
Qed.

End truth. (* holding.truth *)

Module falsity. (* holding.falsity *)

(* Monotonicity of [Kleene3.false] under refinement, for every relation. If
 * [holds r x y] is [Kleene3.false], it remains so when each interval is
 * replaced by a valid refinement of it.
 *)
(* holding.falsity.monotonicity *)
Theorem monotonicity
  : forall (r : Relation)
           {x : Interval} {y : Interval} {x' : Interval} {y' : Interval} .
      Interval.is_valid x' = true ->
      Interval.is_valid y' = true ->
      x [= x' ->
      y [= y' ->
      holds r x y = Kleene3.false ->
      holds r x' y' = Kleene3.false.
Proof.
  intros r x y x' y' v1 v2 r1 r2.
  match &r with | | | | | | | | | | | | | end.
  - intro f.
    ipso (before.falsity.monotonicity &v1 &v2 &r1 &r2 &f).
  - intro f.
    ipso (meets.falsity.monotonicity &v1 &v2 &r1 &r2 &f).
  - intro f.
    ipso (overlaps.falsity.monotonicity &v1 &v2 &r1 &r2 &f).
  - intro f.
    ipso (starts.falsity.monotonicity &v1 &v2 &r1 &r2 &f).
  - intro f.
    ipso (during.falsity.monotonicity &v1 &v2 &r1 &r2 &f).
  - intro f.
    ipso (finishes.falsity.monotonicity &v1 &v2 &r1 &r2 &f).
  - intro f.
    ipso (equals.falsity.monotonicity &v1 &v2 &r1 &r2 &f).
  - intro f.
    ipso (before.falsity.monotonicity &v2 &v1 &r2 &r1 &f).
  - intro f.
    ipso (meets.falsity.monotonicity &v2 &v1 &r2 &r1 &f).
  - intro f.
    ipso (overlaps.falsity.monotonicity &v2 &v1 &r2 &r1 &f).
  - intro f.
    ipso (starts.falsity.monotonicity &v2 &v1 &r2 &r1 &f).
  - intro f.
    ipso (during.falsity.monotonicity &v2 &v1 &r2 &r1 &f).
  - intro f.
    ipso (finishes.falsity.monotonicity &v2 &v1 &r2 &r1 &f).
Qed.

End falsity. (* holding.falsity *)

End holding. (* holding *)

End Allen. (* Allen *)
