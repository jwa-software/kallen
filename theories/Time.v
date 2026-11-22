(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Assert.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Comparable.
From JW Require Import Data.Number.Binary.Bin.
From JW Require Import Data.Number.Binary.Bin0.
From JW Require Import Data.Option.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.

Declare Scope kallen_time_scope.
Delimit Scope kallen_time_scope with time.

(* A time is a time of day: one microsecond of a day, numbered from 0 at
 * midnight. Every day has the same number of them: there is no leap second.
 *)
Module Time. (* Time *)

Local Open Scope jw_bin0_scope.
Local Open Scope jw_bin_decimal_scope.

(* Counts of hours, minutes, seconds and microseconds. *)
Abbreviation Hours := Bin0 (only parsing).
Abbreviation Minutes := Bin0 (only parsing).
Abbreviation Seconds := Bin0 (only parsing).
Abbreviation Microseconds := Bin0 (only parsing).

(* The units are positive numbers, [Bin], so each can be a divisor. *)
(* [Bin] *)
Definition hours_in_day : Bin := 24.

(* [Bin] *)
Definition minutes_in_hour : Bin := 60.

(* [Bin] *)
Definition seconds_in_minute : Bin := 60.

(* [Bin] *)
Definition microseconds_in_second : Bin := 1000000.

(* [Bin] *)
Definition microseconds_in_minute : Bin :=
  (microseconds_in_second * seconds_in_minute)%b.

(* [Bin] *)
Definition microseconds_in_hour : Bin :=
  (microseconds_in_minute * minutes_in_hour)%b.

(* [Bin] *)
Definition microseconds_in_day : Bin :=
  (microseconds_in_hour * hours_in_day)%b.

(* [Microseconds -> Bool] *)
Definition is_valid := fun (n : Microseconds) . Bin0.lt n microseconds_in_day.

(* The number, with the proof that it is valid, so no other count of
 * microseconds can be built into a time.
 *)
Inductive T : Type :=
  | introduction
    : forall (n : Microseconds) . Assert (is_valid n) -> T.

Abbreviation Time := T.

(* [Time -> Microseconds] *)
Definition microsecond_of_day := fun (t : Time) .
  match t with
  | Time.introduction n _ => n
  end.

(* [Time -> Hours] *)
Definition hour := fun (t : Time) .
  microsecond_of_day t /. microseconds_in_hour.

(* [Time -> Minutes] *)
Definition minute := fun (t : Time) .
  (microsecond_of_day t %. microseconds_in_hour) /. microseconds_in_minute.

(* [Time -> Seconds] *)
Definition second := fun (t : Time) .
  ((microsecond_of_day t %. microseconds_in_hour) %. microseconds_in_minute)
  /. microseconds_in_second.

(* [Time -> Microseconds] *)
Definition microsecond := fun (t : Time) .
  ((microsecond_of_day t %. microseconds_in_hour) %. microseconds_in_minute)
  %. microseconds_in_second.

(* A reading of the clock: each of the four numbers is below its bound. *)
(* [Hours -> Minutes -> Seconds -> Microseconds -> Bool] *)
Definition is_valid_clock :=
  fun (hour : Hours) (minute : Minutes) (second : Seconds) (microsecond : Microseconds) .
    (((Bin0.lt hour hours_in_day && Bin0.lt minute minutes_in_hour)
      && Bin0.lt second seconds_in_minute)
      && Bin0.lt microsecond microseconds_in_second)%bool.

(* The microsecond of the day that the clock shows. Each unit stands to the
 * left of its count and the sum is nested from the right, which is the shape
 * the bound of [construction.specification] is proved in.
 *)
(* [Hours -> Minutes -> Seconds -> Microseconds -> Microseconds] *)
Definition microsecond_of_clock :=
  fun (hour : Hours) (minute : Minutes) (second : Seconds) (microsecond : Microseconds) .
    microseconds_in_hour * hour
    + (microseconds_in_minute * minute + (microseconds_in_second * second + microsecond)).

(* The time that the clock shows, [None] when a number is out of
 * range.
 *)
(* [Hours -> Minutes -> Seconds -> Microseconds -> Option Time] *)
Definition make :=
  fun (hour : Hours) (minute : Minutes) (second : Seconds) (microsecond : Microseconds) .
    match is_valid_clock hour minute second microsecond with
    | true =>
        Assert.guard
          (is_valid (microsecond_of_clock hour minute second microsecond))
          (Time.introduction (microsecond_of_clock hour minute second microsecond))
    | false => None
    end.

(* Midnight, and the last microsecond of the day. *)
(* [Time] *)
Definition Min : Time := Time.introduction 0%b0 I.

(* [Time] *)
Definition Max : Time :=
  Time.introduction (Bin0.saturating_sub microseconds_in_day 1) I.

(* [Time -> Time -> Comparison] *)
Definition compare := fun (t1 : Time) (t2 : Time) .
  Bin0.compare (microsecond_of_day t1) (microsecond_of_day t2).

(* [Time -> Time -> Prop] *)
Definition LessThan := fun (t1 : Time) (t2 : Time) .
  microsecond_of_day t1 < microsecond_of_day t2.

Notation "t1 < t2" := (LessThan t1 t2) (only parsing)
  : kallen_time_scope.

(* [Time -> Time -> Prop] *)
Definition LessOrEqual := fun (t1 : Time) (t2 : Time) .
  t1 = t2 \/ LessThan t1 t2.

Notation "t1 <= t2" := (LessOrEqual t1 t2) (only parsing)
  : kallen_time_scope.

Notation "t1 > t2" := (LessThan t2 t1) (only parsing)
  : kallen_time_scope.
Notation "t1 >= t2" := (LessOrEqual t2 t1) (only parsing)
  : kallen_time_scope.

(* Two proofs of one validity are equal, so a time is its number. *)
(* extensionality *)
Theorem extensionality
  : forall (t1 : Time) (t2 : Time) .
      microsecond_of_day t1 = microsecond_of_day t2 -> t1 = t2.
Proof.
  intros t1 t2.
  match &t1 with | introduction n1 a1 end.
  match &t2 with | introduction n2 a2 end.
  simpl microsecond_of_day in |- *.
  intro e.
  extro &a2.
  match &e with | end.
  intro a2.
  leibniz (Assert.uniqueness _ &a1 &a2) in |- *.
  quod idem est.
Qed.

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.transitivity *)
Theorem transitivity
  : forall {t1 : Time} {t2 : Time} {t3 : Time} .
      (t1 < t2)%time -> (t2 < t3)%time -> (t1 < t3)%time.
Proof.
  intros t1 t2 t3 h1 h2.
  simpl LessThan in &h1, &h2 |- *.
  ipso (Bin0.order.strict.transitivity &h1 &h2).
Qed.

End strict. (* order.strict *)

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.specification *)
Theorem specification
  : forall (t1 : Time) (t2 : Time) .
      (compare t1 t2 = Comparison.Lt <-> (t1 < t2)%time)
      /\ (compare t1 t2 = Comparison.Eq <-> t1 = t2).
Proof.
  intros t1 t2.
  simpl compare, LessThan in |- *.
  match
    (Bin0.comparison.specification (microsecond_of_day &t1) (microsecond_of_day &t2))
  with
  | strict equality
  end.
  divide et impera.
  - ipso &strict.
  - divide et impera.
    + intro c.
      ipso (extensionality &t1 &t2 (modus aequans &equality, &c)).
    + intro e.
      ipso (modus aequans &equality, (congru microsecond_of_day, &e)).
Qed.

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (t1 : Time) (t2 : Time) .
      compare t1 t2 = Comparison.transpose (compare t2 t1).
Proof.
  intros t1 t2.
  simpl compare in |- *.
  ipso (Bin0.comparison.antisymmetry (microsecond_of_day &t1) (microsecond_of_day &t2)).
Qed.

End comparison. (* comparison *)

Instance comparable
  : Comparable compare LessThan :=
  {| Comparable.transitivity := @order.strict.transitivity
  ; Comparable.specification := comparison.specification
  ; Comparable.antisymmetry := comparison.antisymmetry |}.

Module bound. (* bound *)

(* bound.range *)
Theorem range
  : forall (t : Time) . (Min <= t)%time /\ (t <= Max)%time.
Proof.
  intro t.
  match &t with | introduction n a end.
  divide et impera.
  - match (Bin0.order.minimum &n) with | same | smaller end.
    + ipso (disjoin (extensionality Min (Time.introduction &n &a) &same), _).
    + ipso (disjoin _, &smaller).
  - lemma below : n < microseconds_in_day.
    {
      ipso
        (modus aequans
          (Comparable.order.strict.reflection &n microseconds_in_day),
          (modus aequans (Assert.specification _), &a)).
    }
    match
      (Comparable.order.strict.trichotomy
        &n
        (Bin0.saturating_sub microseconds_in_day 1))
    with
    | smaller
    | rest
    end.
    + ipso (disjoin _, &smaller).
    + match &rest with | same | greater end.
      * ipso (disjoin (extensionality (Time.introduction &n &a) Max &same), _).
      * (* One more than the last microsecond is the length of the day. *)
        lemma full : microseconds_in_day <= n.
        {
          ipso (Bin0.order.succession _ _ &greater).
        }
        ex
          (Comparable.order.strict.irreflexivity
            _
            (Comparable.order.mixed.left.transitivity &full &below))
          quodlibet.
Qed.

End bound. (* bound *)

Module construction. (* construction *)

(* The bound on the microsecond of the day is three steps of one fact: a
 * count below its bound, with a rest below one unit, stays below the bound
 * times the unit. Each unit is defined as the unit below it times its bound,
 * so the steps chain.
 *)
(* construction.specification *)
Theorem specification
  : forall (hour : Hours) (minute : Minutes) (second : Seconds) (microsecond : Microseconds) .
      (((hour < hours_in_day /\ minute < minutes_in_hour)
        /\ second < seconds_in_minute)
        /\ microsecond < microseconds_in_second)
      <-> forsome (t : Time) . make hour minute second microsecond = Some t.
Proof.
  intros hour minute second microsecond.
  divide et impera.
  - intro fields.
    match &fields with | rest pu end.
    match &rest with | rest' ps end.
    match &rest' with | ph pm end.
    lemma bounded
      : microsecond_of_clock &hour &minute &second &microsecond < microseconds_in_day.
    {
      simpl microsecond_of_clock in |- *.
      ipso
        (Bin0.order.positional.boundedness
          microseconds_in_hour &hour hours_in_day _ &ph
          (Bin0.order.positional.boundedness
            microseconds_in_minute &minute minutes_in_hour _ &pm
            (Bin0.order.positional.boundedness
              microseconds_in_second &second seconds_in_minute &microsecond &ps &pu))).
    }
    lemma a
      : Assert (is_valid (microsecond_of_clock &hour &minute &second &microsecond)).
    {
      simpl is_valid in |- *.
      ipso
        (modus aequans
          (Assert.specification _),
          (modus aequans
            (Comparable.order.strict.reflection
              (microsecond_of_clock &hour &minute &second &microsecond)
              microseconds_in_day),
            &bounded)).
    }
    exists
      (Time.introduction (microsecond_of_clock &hour &minute &second &microsecond) &a).
    simpl make, is_valid_clock in |- *.
    leibniz
      (modus aequans (Comparable.order.strict.reflection &hour hours_in_day), &ph),
      (modus aequans (Comparable.order.strict.reflection &minute minutes_in_hour), &pm),
      (modus aequans (Comparable.order.strict.reflection &second seconds_in_minute), &ps),
      (modus aequans
        (Comparable.order.strict.reflection &microsecond microseconds_in_second),
        &pu)
      in |- *.
    simpl Bool.and in |- *.
    ipso (Assert.guarding.evaluation _ _ &a).
  - simpl make in |- *.
    match (is_valid_clock &hour &minute &second &microsecond) with | | end |- c.
    + intro made.
      simpl is_valid_clock in &c.
      let proof all := modus aequans (Assert.specification _), &c.
      match (modus aequans (Assert.conjunction _ _), &all) with | rest au end.
      match (modus aequans (Assert.conjunction _ _), &rest) with | rest' asec end.
      match (modus aequans (Assert.conjunction _ _), &rest') with | ah am end.
      ipso
        (conjoin
          (conjoin
            (conjoin
              (modus aequans
                (Comparable.order.strict.reflection &hour hours_in_day),
                (modus aequans (Assert.specification _), &ah)),
              (modus aequans
                (Comparable.order.strict.reflection &minute minutes_in_hour),
                (modus aequans (Assert.specification _), &am))),
            (modus aequans
              (Comparable.order.strict.reflection &second seconds_in_minute),
              (modus aequans (Assert.specification _), &asec))),
          (modus aequans
            (Comparable.order.strict.reflection &microsecond microseconds_in_second),
            (modus aequans (Assert.specification _), &au))).
    + intro made.
      match &made with | t e end.
      ex &e quodlibet.
Qed.

(* construction.evaluation *)
Theorem evaluation
  : forall (hour : Hours) (minute : Minutes) (second : Seconds) (microsecond : Microseconds)
      (t : Time) .
      make hour minute second microsecond = Some t ->
      microsecond_of_day t = microsecond_of_clock hour minute second microsecond.
Proof.
  intros hour minute second microsecond t.
  simpl make in |- *.
  match (is_valid_clock &hour &minute &second &microsecond) with | | end.
  - intro e.
    match (Assert.guarding.inversion _ _ _ &e) with | a same end.
    leibniz <- &same in |- *.
    simpl microsecond_of_day in |- *.
    quod idem est.
  - intro e.
    ex &e quodlibet.
Qed.

(* Each field no greater gives a time no later. This is the order of the
 * fields one by one, which is what a time written to a coarser unit and the
 * same time written to a finer one stand in.
 *)
(* construction.monotonicity *)
Theorem monotonicity
  : forall (hour1 : Hours) (minute1 : Minutes) (second1 : Seconds)
      (microsecond1 : Microseconds)
      (hour2 : Hours) (minute2 : Minutes) (second2 : Seconds)
      (microsecond2 : Microseconds)
      (t1 : Time) (t2 : Time) .
      make hour1 minute1 second1 microsecond1 = Some t1 ->
      make hour2 minute2 second2 microsecond2 = Some t2 ->
      hour1 <= hour2 ->
      minute1 <= minute2 ->
      second1 <= second2 ->
      microsecond1 <= microsecond2 ->
      (t1 <= t2)%time.
Proof.
  intros hour1 minute1 second1 microsecond1 hour2 minute2 second2 microsecond2 t1 t2.
  intros e1 e2 by_hour by_minute by_second by_microsecond.
  lemma numbers : microsecond_of_day t1 <= microsecond_of_day t2.
  {
    leibniz
      (evaluation &hour1 &minute1 &second1 &microsecond1 &t1 &e1),
      (evaluation &hour2 &minute2 &second2 &microsecond2 &t2 &e2)
      in |- *.
    simpl microsecond_of_clock in |- *.
    ipso
      (Bin0.addition.order.accumulation
        _ _ _ _
        (Bin0.multiplication.left.order.monotonicity
          microseconds_in_hour &hour1 &hour2 &by_hour)
        (Bin0.addition.order.accumulation
          _ _ _ _
          (Bin0.multiplication.left.order.monotonicity
            microseconds_in_minute &minute1 &minute2 &by_minute)
          (Bin0.addition.order.accumulation
            _ _ _ _
            (Bin0.multiplication.left.order.monotonicity
              microseconds_in_second &second1 &second2 &by_second)
            &by_microsecond))).
  }
  match &numbers with | same | smaller end.
  - ipso (disjoin (extensionality &t1 &t2 &same), _).
  - ipso (disjoin _, &smaller).
Qed.

End construction. (* construction *)

Module field. (* field *)

(* field.boundedness *)
Theorem boundedness
  : forall (t : Time) .
      ((hour t < hours_in_day /\ minute t < minutes_in_hour)
        /\ second t < seconds_in_minute)
      /\ microsecond t < microseconds_in_second.
Proof.
  intro t.
  match &t with | introduction n a end.
  (* A number below [k * b] has a quotient by [k] below [b]. *)
  lemma quotient
    : forall (m : Bin0) (k : Bin) (b : Bin0) . m < k * b -> m /. k < b.
  {
    intros m k b h.
    match (Comparable.order.strict.trichotomy (&m /. &k) &b) with
    | smaller
    | rest
    end.
    - ipso &smaller.
    - lemma over : b <= m /. k.
      {
        match &rest with | same | greater end.
        - ipso (disjoin (symm &same), _).
        - ipso (disjoin _, &greater).
      }
      let proof low := modus aequans (Bin0.division.characterization &b &m &k), &over.
      leibniz (Bin0.multiplication.commutativity &b (Bin0.Positive &k)) in &low.
      ex
        (Comparable.order.strict.irreflexivity
          _
          (Comparable.order.mixed.left.transitivity &low &h))
        quodlibet.
  }
  lemma below : n < microseconds_in_day.
  {
    ipso
      (modus aequans
        (Comparable.order.strict.reflection &n microseconds_in_day),
        (modus aequans (Assert.specification _), &a)).
  }
  match (Bin0.division.specification &n microseconds_in_hour) with | _ r1 end.
  match
    (Bin0.division.specification (&n %. microseconds_in_hour) microseconds_in_minute)
  with
  | _ r2
  end.
  match
    (Bin0.division.specification
      ((&n %. microseconds_in_hour) %. microseconds_in_minute)
      microseconds_in_second)
  with
  | _ r3
  end.
  ipso
    (conjoin
      (conjoin
        (conjoin
          (&quotient &n microseconds_in_hour hours_in_day &below),
          (&quotient
            (&n %. microseconds_in_hour)
            microseconds_in_minute
            minutes_in_hour
            &r1)),
        (&quotient
          ((&n %. microseconds_in_hour) %. microseconds_in_minute)
          microseconds_in_second
          seconds_in_minute
          &r2)),
      &r3).
Qed.

(* field.reconstruction *)
Theorem reconstruction
  : forall (t : Time) . make (hour t) (minute t) (second t) (microsecond t) = Some t.
Proof.
  intro t.
  (* Three divisions, each giving back the number it took apart. *)
  lemma rebuilt
    : forall (n : Bin0) .
        microsecond_of_clock
          (n /. microseconds_in_hour)
          ((n %. microseconds_in_hour) /. microseconds_in_minute)
          (((n %. microseconds_in_hour) %. microseconds_in_minute)
            /. microseconds_in_second)
          (((n %. microseconds_in_hour) %. microseconds_in_minute)
            %. microseconds_in_second)
        = n.
  {
    intro n.
    simpl microsecond_of_clock in |- *.
    match (Bin0.division.specification &n microseconds_in_hour) with | e1 _ end.
    match
      (Bin0.division.specification (&n %. microseconds_in_hour) microseconds_in_minute)
    with
    | e2 _
    end.
    match
      (Bin0.division.specification
        ((&n %. microseconds_in_hour) %. microseconds_in_minute)
        microseconds_in_second)
    with
    | e3 _
    end.
    leibniz
      (Bin0.multiplication.commutativity
        microseconds_in_second
        (((&n %. microseconds_in_hour) %. microseconds_in_minute)
          /. microseconds_in_second)),
      (Bin0.multiplication.commutativity
        microseconds_in_minute
        ((&n %. microseconds_in_hour) /. microseconds_in_minute)),
      (Bin0.multiplication.commutativity
        microseconds_in_hour
        (&n /. microseconds_in_hour))
      in |- *.
    leibniz &e3 in |- *.
    leibniz &e2 in |- *.
    ipso &e1.
  }
  match
    (modus aequans
      (construction.specification (hour &t) (minute &t) (second &t) (microsecond &t)),
      (boundedness &t))
  with
  | made e
  end.
  lemma same : made = t.
  {
    lemma numbers : microsecond_of_day made = microsecond_of_day t.
    {
      leibniz (construction.evaluation _ _ _ _ _ &e) in |- *.
      ipso (&rebuilt (microsecond_of_day &t)).
    }
    ipso (extensionality &made &t &numbers).
  }
  leibniz &same in &e.
  ipso &e.
Qed.

(* A quotient and a remainder are unique, so the fields of a time that was
 * made are the four numbers it was made from.
 *)
(* field.inversion *)
Theorem inversion
  : forall (hour : Hours) (minute : Minutes) (second : Seconds) (microsecond : Microseconds)
      (t : Time) .
      make hour minute second microsecond = Some t ->
      ((Time.hour t = hour /\ Time.minute t = minute) /\ Time.second t = second)
      /\ Time.microsecond t = microsecond.
Proof.
  intros hour minute second microsecond t e.
  let proof number :=
    construction.evaluation &hour &minute &second &microsecond &t &e.
  lemma made : forsome (x : Time) . make &hour &minute &second &microsecond = Some x.
  {
    exists &t.
    ipso &e.
  }
  match
    (modus aequans
      (construction.specification &hour &minute &second &microsecond),
      &made)
  with
  | rest pu
  end.
  match &rest with | rest' ps end.
  match &rest' with | ph pm end.
  (* A unit times a count, plus a rest below the unit, divides back into the
   * count and the rest.
   *)
  lemma split
    : forall (k : Bin) (q : Bin0) (r : Bin0) .
        r < k -> ((k * q + r) /. k = q) /\ ((k * q + r) %. k = r).
  {
    intros k q r h.
    lemma turned : q * k + r = k * q + r.
    {
      leibniz (Bin0.multiplication.commutativity &q (Bin0.Positive &k)) in |- *.
      quod idem est.
    }
    ipso (Bin0.division.uniqueness _ &k &q &r (conjoin &turned, &h)).
  }
  let proof b1 :=
    Bin0.order.positional.boundedness
      microseconds_in_second &second seconds_in_minute &microsecond &ps &pu.
  let proof b2 :=
    Bin0.order.positional.boundedness
      microseconds_in_minute &minute minutes_in_hour
      (microseconds_in_second * &second + &microsecond)
      &pm &b1.
  match
    (&split
      microseconds_in_hour
      &hour
      (microseconds_in_minute * &minute
        + (microseconds_in_second * &second + &microsecond))
      &b2)
  with
  | q1 r1
  end.
  match
    (&split
      microseconds_in_minute
      &minute
      (microseconds_in_second * &second + &microsecond)
      &b1)
  with
  | q2 r2
  end.
  match (&split microseconds_in_second &second &microsecond &pu) with | q3 r3 end.
  simpl Time.hour, Time.minute, Time.second, Time.microsecond in |- *.
  leibniz &number in |- *.
  simpl microsecond_of_clock in |- *.
  leibniz &r1 in |- *.
  leibniz &r2 in |- *.
  ipso (conjoin (conjoin (conjoin &q1, &q2), &q3), &r3).
Qed.

End field. (* field *)

End Time. (* Time *)

Abbreviation Time := Time.T.

Export (notations) Time.

Existing Instance Time.comparable.
