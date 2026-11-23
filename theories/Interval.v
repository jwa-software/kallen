(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Assert.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Base.Kleene3.
From JW Require Import Data.Comparable.
From JW Require Import Data.Option.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.
From KAllen Require Import Chronon.
From KAllen Require Import Instant.

Declare Scope kallen_interval_scope.
Delimit Scope kallen_interval_scope with interval.

(* An interval is two instants, its lower end and its upper end, and both ends
 * belong to it. Each end is known only up to a range, so the interval stands
 * for every pair of chronons, one from each end, with the first not after
 * the second.
 *)
Module Interval. (* Interval *)

Local Open Scope kallen_chronon_scope.

(* The lower end, then the upper end. The type does not ask that the interval
 * is valid: [is_valid] tests it.
 *)
Inductive T : Type :=
  | introduction
    : Instant -> Instant -> T.

Abbreviation Interval := T.

(* [Interval -> Instant] *)
Definition lower_end := fun (i : Interval) .
  match i with
  | Interval.introduction l _ => l
  end.

(* [Interval -> Instant] *)
Definition upper_end := fun (i : Interval) .
  match i with
  | Interval.introduction _ h => h
  end.

(* The interval whose ends are known to be [c1] and [c2]. *)
(* [Chronon -> Chronon -> Interval] *)
Definition determinate := fun (c1 : Chronon) (c2 : Chronon) .
  Interval.introduction (Instant.determinate c1) (Instant.determinate c2).

(* Both ends are valid, and the earliest chronon of the lower end is not after
 * the latest of the upper end. The lower end may be after the upper end for
 * some of their chronons: those pairs are not part of the interval.
 *)
(* [Interval -> Bool] *)
Definition is_valid := fun (i : Interval) .
  match Instant.le (lower_end i) (upper_end i) with
  | Kleene3.true    => (Instant.is_valid (lower_end i) && Instant.is_valid (upper_end i))%bool
  | Kleene3.unknown => (Instant.is_valid (lower_end i) && Instant.is_valid (upper_end i))%bool
  | Kleene3.false   => false
  end.

(* A pair of chronons that the interval stands for. *)
(* [Interval -> Chronon -> Chronon -> Prop] *)
Definition Completion := fun (i : Interval) (c1 : Chronon) (c2 : Chronon) .
  (Instant.Completion (lower_end i) c1 /\ Instant.Completion (upper_end i) c2) /\ c1 <= c2.

(* [i1] is known at least as well as [i2]: each end refines the same end of
 * [i2].
 *)
(* [Interval -> Interval -> Prop] *)
Definition Refines := fun (i1 : Interval) (i2 : Interval) .
  (lower_end i2 [= lower_end i1)%instant /\ (upper_end i2 [= upper_end i1)%instant.

(* The order of information on intervals: [i1 [= i2] says that [i2] refines
 * [i1].
 *)
Notation "i1 [= i2" := (Refines i2 i1) (only parsing)
  : kallen_interval_scope.
Notation "i1 =] i2" := (Refines i1 i2) (only parsing)
  : kallen_interval_scope.

Local Open Scope kallen_interval_scope.

(* The span of the lower ends, then the span of the upper ends: the least
 * interval, end by end, that both intervals refine.
 *)
(* [Interval -> Interval -> Interval] *)
Definition span := fun (i1 : Interval) (i2 : Interval) .
  Interval.introduction
    (Instant.span (lower_end i1) (lower_end i2))
    (Instant.span (upper_end i1) (upper_end i2)).

(* The intersection of the lower ends, then that of the upper ends. An end
 * of the result is not valid when the two ends share no chronon.
 *)
(* [Interval -> Interval -> Interval] *)
Definition intersection := fun (i1 : Interval) (i2 : Interval) .
  Interval.introduction
    (Instant.intersection (lower_end i1) (lower_end i2))
    (Instant.intersection (upper_end i1) (upper_end i2)).

(* Whether an end, as it is written, belongs to the interval. *)
Inductive Bound : Type :=
  | Closed : Bound
  | Open   : Bound.

(* The lower end as a closed one: an open lower end starts one chronon later. *)
(* [Bound -> Instant -> Option Instant] *)
Definition normalize_lower_end := fun (b : Bound) (i : Instant) .
  match b with
  | Closed => Some i
  | Open   => Instant.successor i
  end.

(* The upper end as a closed one: an open upper end stops one chronon
 * earlier.
 *)
(* [Bound -> Instant -> Option Instant] *)
Definition normalize_upper_end := fun (b : Bound) (i : Instant) .
  match b with
  | Closed => Some i
  | Open   => Instant.predecessor i
  end.

(* [Interval -> Option Interval] *)
Definition validate := fun (i : Interval) .
  match is_valid i with
  | true  => Some i
  | false => None
  end.

(* The interval between two ends as they are written, [None] when an open
 * end has no chronon to step to or the result is not valid.
 *)
(* [Bound -> Instant -> Instant -> Bound -> Option Interval] *)
Definition make := fun (b1 : Bound) (i1 : Instant) (i2 : Instant) (b2 : Bound) .
  match normalize_lower_end b1 i1 with
  | None   => None
  | Some l =>
      match normalize_upper_end b2 i2 with
      | None   => None
      | Some h => validate (Interval.introduction l h)
      end
  end.

Module refinement. (* refinement *)

(* refinement.reflexivity *)
Theorem reflexivity : forall (i : Interval) . i [= i.
Proof.
  intro i.
  simpl Refines in |- *.
  ipso
    (conjoin
      (Instant.refinement.reflexivity (lower_end &i)),
      (Instant.refinement.reflexivity (upper_end &i))).
Qed.

(* refinement.transitivity *)
Theorem transitivity
  : forall {i1 : Interval} {i2 : Interval} {i3 : Interval} .
      i1 [= i2 -> i2 [= i3 -> i1 [= i3.
Proof.
  intros i1 i2 i3 h k.
  simpl Refines in &h, &k |- *.
  match &h with | lower1 upper1 end.
  match &k with | lower2 upper2 end.
  ipso
    (conjoin
      (Instant.refinement.transitivity &lower1 &lower2),
      (Instant.refinement.transitivity &upper1 &upper2)).
Qed.

End refinement. (* refinement *)

Module span. (* span *)

Module left. (* span.left *)

(* span.left.refinement *)
Theorem refinement
  : forall (i1 : Interval) (i2 : Interval) . span i1 i2 [= i1.
Proof.
  intros i1 i2.
  simpl Refines in |- *.
  ipso
    (conjoin
      (Instant.span.left.refinement (lower_end &i1) (lower_end &i2)),
      (Instant.span.left.refinement (upper_end &i1) (upper_end &i2))).
Qed.

End left. (* span.left *)

Module right. (* span.right *)

(* span.right.refinement *)
Theorem refinement
  : forall (i1 : Interval) (i2 : Interval) . span i1 i2 [= i2.
Proof.
  intros i1 i2.
  simpl Refines in |- *.
  ipso
    (conjoin
      (Instant.span.right.refinement (lower_end &i1) (lower_end &i2)),
      (Instant.span.right.refinement (upper_end &i1) (upper_end &i2))).
Qed.

End right. (* span.right *)

End span. (* span *)

Module intersection. (* intersection *)

Module left. (* intersection.left *)

(* intersection.left.refinement *)
Theorem refinement
  : forall (i1 : Interval) (i2 : Interval) . i1 [= intersection i1 i2.
Proof.
  intros i1 i2.
  simpl Refines in |- *.
  ipso
    (conjoin
      (Instant.intersection.left.refinement (lower_end &i1) (lower_end &i2)),
      (Instant.intersection.left.refinement (upper_end &i1) (upper_end &i2))).
Qed.

End left. (* intersection.left *)

Module right. (* intersection.right *)

(* intersection.right.refinement *)
Theorem refinement
  : forall (i1 : Interval) (i2 : Interval) . i2 [= intersection i1 i2.
Proof.
  intros i1 i2.
  simpl Refines in |- *.
  ipso
    (conjoin
      (Instant.intersection.right.refinement (lower_end &i1) (lower_end &i2)),
      (Instant.intersection.right.refinement (upper_end &i1) (upper_end &i2))).
Qed.

End right. (* intersection.right *)

End intersection. (* intersection *)

Module completion. (* completion *)

(* A world, taken as an interval with determinate ends, refines the interval:
 * a completion of an end is a determinate instant inside that end.
 *)
(* completion.refinement *)
Theorem refinement
  : forall (i : Interval) (c1 : Chronon) (c2 : Chronon) .
      Completion i c1 c2 -> i [= determinate c1 c2.
Proof.
  intros i c1 c2 w.
  simpl Completion in &w.
  match &w with | ends _ end.
  ipso &ends.
Qed.

End completion. (* completion *)

Module validity. (* validity *)

(* validity.ends *)
Theorem ends
  : forall (i : Interval) .
      is_valid i = true ->
      Instant.is_valid (lower_end i) = true /\ Instant.is_valid (upper_end i) = true.
Proof.
  intro i.
  lemma both
    : (Instant.is_valid (lower_end i) && Instant.is_valid (upper_end i))%bool = true ->
      Instant.is_valid (lower_end i) = true /\ Instant.is_valid (upper_end i) = true.
  {
    intro h.
    let proof a := modus aequans (Assert.specification _), &h.
    match (modus aequans (Assert.conjunction _ _), &a) with | lower upper end.
    let proof l := modus aequans (Assert.specification _), &lower.
    let proof u := modus aequans (Assert.specification _), &upper.
    ipso (conjoin &l, &u).
  }
  simpl is_valid in |- *.
  match (Instant.le (lower_end &i) (upper_end &i)) with | | | end.
  - ipso &both.
  - ipso &both.
  - intro h.
    ex &h quodlibet.
Qed.

(* The earliest chronon of the lower end and the latest of the upper end are
 * the pair most likely to be in order: when they are not, no pair is.
 *)
(* validity.specification *)
Theorem specification
  : forall (i : Interval) .
      Instant.is_valid (lower_end i) = true ->
      Instant.is_valid (upper_end i) = true ->
      (is_valid i = true
        <-> forsome (c1 : Chronon) . forsome (c2 : Chronon) . Completion i c1 c2).
Proof.
  intros i v1 v2.
  let proof w1 :=
    modus aequans
      (Comparable.order.reflection
        (Instant.earliest (lower_end &i))
        (Instant.latest (lower_end &i))),
      &v1.
  let proof w2 :=
    modus aequans
      (Comparable.order.reflection
        (Instant.earliest (upper_end &i))
        (Instant.latest (upper_end &i))),
      &v2.
  simpl is_valid in |- *.
  divide et impera.
  - match (Instant.le (lower_end &i) (upper_end &i)) with | | | end |- c.
    + intro h.
      exists (Instant.latest (lower_end &i)).
      exists (Instant.earliest (upper_end &i)).
      simpl Completion, Instant.Completion in |- *.
      ipso
        (conjoin
          (conjoin
            (conjoin &w1, (Comparable.order.reflexivity _)),
            (conjoin (Comparable.order.reflexivity _), &w2)),
          (modus aequans (Instant.le.truth.reflection (lower_end &i) (upper_end &i)), &c)).
    + intro h.
      exists (Instant.earliest (lower_end &i)).
      exists (Instant.latest (upper_end &i)).
      lemma ordered : Instant.earliest (lower_end i) <= Instant.latest (upper_end i).
      {
        match
          (Comparable.order.totality
            (Instant.earliest (lower_end &i))
            (Instant.latest (upper_end &i)))
        with
        | forward
        | backward
        end.
        - ipso &forward.
        - match &backward with | same | smaller end.
          + ipso (disjoin (symm &same), _).
          + lemma inverted : Instant.le (lower_end i) (upper_end i) = Kleene3.false.
            {
              ipso
                (modus aequans
                  (Instant.le.falsity.reflection (lower_end &i) (upper_end &i)),
                  (conjoin
                    (Comparable.order.mixed.right.transitivity
                      (Comparable.order.mixed.left.transitivity &w2 &smaller)
                      &w1),
                    &smaller)).
            }
            leibniz &inverted in &c.
            ex &c quodlibet.
      }
      simpl Completion, Instant.Completion in |- *.
      ipso
        (conjoin
          (conjoin
            (conjoin (Comparable.order.reflexivity _), &w1),
            (conjoin &w2, (Comparable.order.reflexivity _))),
          &ordered).
    + intro h.
      ex &h quodlibet.
  - intro worlds.
    match &worlds with | c1 rest end.
    match &rest with | c2 completion end.
    simpl Completion in &completion.
    match &completion with | ends ordered end.
    match &ends with | k1 k2 end.
    match (Instant.le (lower_end &i) (upper_end &i)) with | | | end |- c.
    + leibniz &v1, &v2 in |- *.
      ipso (Identity.reflexivity _).
    + leibniz &v1, &v2 in |- *.
      ipso (Identity.reflexivity _).
    + let proof after :=
        modus aequans
          (Instant.le.falsity.specification (lower_end &i) (upper_end &i) &v1 &v2),
          &c.
      ex
        (Comparable.order.strict.irreflexivity
          _
          (Comparable.order.mixed.left.transitivity
            &ordered
            (&after &c1 &c2 &k1 &k2)))
        quodlibet.
Qed.

End validity. (* validity *)

Module construction. (* construction *)

(* What [make] answers is valid, and its ends are the closed ends. *)
(* construction.specification *)
Theorem specification
  : forall (b1 : Bound) (i1 : Instant) (i2 : Instant) (b2 : Bound) (i : Interval) .
      make b1 i1 i2 b2 = Some i ->
      (is_valid i = true /\ normalize_lower_end b1 i1 = Some (lower_end i))
      /\ normalize_upper_end b2 i2 = Some (upper_end i).
Proof.
  intros b1 i1 i2 b2 i.
  simpl make in |- *.
  match (normalize_lower_end &b1 &i1) with | None | Some l end.
  - intro h.
    ex &h quodlibet.
  - match (normalize_upper_end &b2 &i2) with | None | Some h end.
    + intro e.
      ex &e quodlibet.
    + simpl validate in |- *.
      match (is_valid (Interval.introduction &l &h)) with | | end |- valid.
      * intro e.
        leibniz <- (Option.some.injectivity &e) in |- *.
        ipso
          (conjoin
            (conjoin &valid, (refl (Some &l))),
            (refl (Some &h))).
      * intro e.
        ex &e quodlibet.
Qed.

(* Two closed ends are taken as they are. *)
(* construction.closure *)
Theorem closure
  : forall (i1 : Instant) (i2 : Instant) .
      is_valid (Interval.introduction i1 i2) = true ->
      make Closed i1 i2 Closed = Some (Interval.introduction i1 i2).
Proof.
  intros i1 i2 valid.
  simpl make, normalize_lower_end, normalize_upper_end, validate in |- *.
  leibniz &valid in |- *.
  ipso (Identity.reflexivity _).
Qed.

End construction. (* construction *)

End Interval. (* Interval *)

Abbreviation Interval := Interval.T.

Export (notations) Interval.
