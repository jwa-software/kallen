(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Assert.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Calendar.Gregorian.Date.
From JW Require Import Data.Comparable.
From JW Require Import Data.Number.Binary.Bin.
From JW Require Import Data.Number.Binary.Bin0.
From JW Require Import Data.Option.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.
From KAllen Require Import Chronon.
From KAllen Require Import CivilTime.
From KAllen Require Import Instant.
From KAllen Require Import Precision.
From KAllen Require Import Time.

(* A partial date-time is a civil time read only down to a precision; the
 * finer fields are ignored. It stands for every civil time that agrees with
 * it that far, from [first] to [last].
 *)
Module PartialDateTime. (* PartialDateTime *)

Local Open Scope jw_bin0_scope.
Local Open Scope jw_bin_decimal_scope.

(* The precision, and one civil time that the value stands for. *)
Inductive T : Type :=
  | introduction
    : Precision -> CivilTime -> T.

Abbreviation PartialDateTime := T.

(* [PartialDateTime -> Precision] *)
Definition precision := fun (x : PartialDateTime) .
  match x with
  | PartialDateTime.introduction p _ => p
  end.

(* [PartialDateTime -> CivilTime] *)
Definition civil_time := fun (x : PartialDateTime) .
  match x with
  | PartialDateTime.introduction _ c => c
  end.

(* [hi] when the precision [p] reaches the unit, [lo] when it stops at a
 * coarser one. Every field of [first] and [last] is such a choice.
 *)
(* [forall {A : Type} . Precision -> Precision -> A -> A -> A] *)
Definition select :=
  fun {A : Type} (unit : Precision) (p : Precision) (hi : A) (lo : A) .
    match Comparable.le Precision.compare unit p with
    | true  => hi
    | false => lo
    end.

(* [Bin] *)
Definition microseconds_in_millisecond : Bin := 1000.

(* [Bin] *)
Definition milliseconds_in_second : Bin := 1000.

(* The first day of the year or of the month, when the precision stops
 * there.
 *)
(* [Precision -> Date -> Date] *)
Definition first_date := fun (p : Precision) (d : Date) .
  select Precision.Day p d
    (select Precision.Month p (Date.first_day_of_month d) (Date.first_day_of_year d)).

(* [Precision -> Date -> Date] *)
Definition last_date := fun (p : Precision) (d : Date) .
  select Precision.Day p d
    (select Precision.Month p (Date.last_day_of_month d) (Date.last_day_of_year d)).

(* The microsecond field: itself, or the start of its millisecond, or 0. *)
(* [Precision -> Time.Microseconds -> Time.Microseconds] *)
Definition first_microsecond := fun (p : Precision) (u : Time.Microseconds) .
  select Precision.Microsecond p u
    (select Precision.Millisecond p
      (microseconds_in_millisecond * (u /. microseconds_in_millisecond))
      0%b0).

(* The microsecond field: itself, or the end of its millisecond, or the last
 * microsecond of a second.
 *)
(* [Precision -> Time.Microseconds -> Time.Microseconds] *)
Definition last_microsecond := fun (p : Precision) (u : Time.Microseconds) .
  select Precision.Microsecond p u
    (select Precision.Millisecond p
      (microseconds_in_millisecond * (u /. microseconds_in_millisecond)
       + Bin0.saturating_sub microseconds_in_millisecond 1)
      (Bin0.saturating_sub Time.microseconds_in_second 1)).

(* The clock with every field finer than the precision at its least. The
 * fields stay in range, so [Time.make] answers [Some]; [time.first.construction]
 * proves it, and the time [t] given to [Option.unwrap_or] is never used.
 *)
(* [Precision -> Time -> Time] *)
Definition first_time := fun (p : Precision) (t : Time) .
  Option.unwrap_or t
    (Time.make
      (select Precision.Hour p (Time.hour t) 0%b0)
      (select Precision.Minute p (Time.minute t) 0%b0)
      (select Precision.Second p (Time.second t) 0%b0)
      (first_microsecond p (Time.microsecond t))).

(* The clock with every field finer than the precision at its greatest. *)
(* [Precision -> Time -> Time] *)
Definition last_time := fun (p : Precision) (t : Time) .
  Option.unwrap_or t
    (Time.make
      (select Precision.Hour p (Time.hour t) (Bin0.saturating_sub Time.hours_in_day 1))
      (select
        Precision.Minute p (Time.minute t) (Bin0.saturating_sub Time.minutes_in_hour 1))
      (select
        Precision.Second p (Time.second t) (Bin0.saturating_sub Time.seconds_in_minute 1))
      (last_microsecond p (Time.microsecond t))).

(* The earliest civil time that the value stands for. As for [first_time],
 * the civil time given to [Option.unwrap_or] is never used.
 *)
(* [PartialDateTime -> CivilTime] *)
Definition first := fun (x : PartialDateTime) .
  Option.unwrap_or (civil_time x)
    (CivilTime.make
      (first_date (precision x) (CivilTime.date (civil_time x)))
      (first_time (precision x) (CivilTime.time (civil_time x)))
      (CivilTime.offset (civil_time x))).

(* The latest civil time that the value stands for. *)
(* [PartialDateTime -> CivilTime] *)
Definition last := fun (x : PartialDateTime) .
  Option.unwrap_or (civil_time x)
    (CivilTime.make
      (last_date (precision x) (CivilTime.date (civil_time x)))
      (last_time (precision x) (CivilTime.time (civil_time x)))
      (CivilTime.offset (civil_time x))).

(* [PartialDateTime -> Instant] *)
Definition instant := fun (x : PartialDateTime) .
  Instant.introduction (CivilTime.chronon (first x)) (CivilTime.chronon (last x)).

(* The same civil time read only down to [q], or left as it is when its
 * precision is already coarser.
 *)
(* [Precision -> PartialDateTime -> PartialDateTime] *)
Definition truncate := fun (q : Precision) (x : PartialDateTime) .
  PartialDateTime.introduction
    (Comparable.min Precision.compare q (precision x))
    (civil_time x).

Module selection. (* selection *)

(* What holds of both choices holds of the one taken. *)
(* selection.preservation *)
Theorem preservation
  : forall {A : Type} (P : A -> Prop) (unit : Precision) (p : Precision)
      (hi : A) (lo : A) .
      P hi -> P lo -> P (select unit p hi lo).
Proof.
  intros A P unit p hi lo h l.
  simpl select in |- *.
  match (Comparable.le Precision.compare &unit &p) with | | end.
  - ipso &h.
  - ipso &l.
Qed.

(* The choices are measured by [f], a number: a field is its own measure and
 * a date is measured by its day number. A finer precision reaches every unit
 * that a coarser one reaches, so of the four pairs of choices one cannot
 * occur.
 *)
(* selection.monotonicity *)
Theorem monotonicity
  : forall {A : Type} (f : A -> Bin0) (unit : Precision) (p1 : Precision)
      (p2 : Precision) (hi1 : A) (lo1 : A) (hi2 : A) (lo2 : A) .
      (p1 <= p2)%precision ->
      f hi1 <= f hi2 ->
      f lo1 <= f lo2 ->
      f lo1 <= f hi2 ->
      f (select unit p1 hi1 lo1) <= f (select unit p2 hi2 lo2).
Proof.
  intros A f unit p1 p2 hi1 lo1 hi2 lo2 finer high low across.
  simpl select in |- *.
  match (Comparable.le Precision.compare &unit &p1) with | | end |- c1.
  - match (Comparable.le Precision.compare &unit &p2) with | | end |- c2.
    + ipso &high.
    + let proof reached := modus aequans (Comparable.order.reflection &unit &p1), &c1.
      let proof further := Comparable.order.transitivity _ _ _ &reached &finer.
      leibniz (modus aequans (Comparable.order.reflection &unit &p2), &further) in &c2.
      ex &c2 quodlibet.
  - match (Comparable.le Precision.compare &unit &p2) with | | end.
    + ipso &across.
    + ipso &low.
Qed.

(* selection.antitonicity *)
Theorem antitonicity
  : forall {A : Type} (f : A -> Bin0) (unit : Precision) (p1 : Precision)
      (p2 : Precision) (hi1 : A) (lo1 : A) (hi2 : A) (lo2 : A) .
      (p1 <= p2)%precision ->
      f hi2 <= f hi1 ->
      f lo2 <= f lo1 ->
      f hi2 <= f lo1 ->
      f (select unit p2 hi2 lo2) <= f (select unit p1 hi1 lo1).
Proof.
  intros A f unit p1 p2 hi1 lo1 hi2 lo2 finer high low across.
  simpl select in |- *.
  match (Comparable.le Precision.compare &unit &p1) with | | end |- c1.
  - match (Comparable.le Precision.compare &unit &p2) with | | end |- c2.
    + ipso &high.
    + let proof reached := modus aequans (Comparable.order.reflection &unit &p1), &c1.
      let proof further := Comparable.order.transitivity _ _ _ &reached &finer.
      leibniz (modus aequans (Comparable.order.reflection &unit &p2), &further) in &c2.
      ex &c2 quodlibet.
  - match (Comparable.le Precision.compare &unit &p2) with | | end.
    + ipso &across.
    + ipso &low.
Qed.

End selection. (* selection *)

Module limit. (* limit *)

(* The greatest value of a field is one less than its bound [b]. *)

(* limit.positivity *)
Theorem positivity : forall (b : Bin) . 0%b0 < b.
Proof.
  intro b.
  simpl Bin0.LessThan in |- *.
  exists &b.
  ipso (Identity.reflexivity _).
Qed.

(* limit.decomposition *)
Theorem decomposition : forall (b : Bin) . 1 + Bin0.saturating_sub b 1 = b.
Proof.
  intro b.
  lemma one : 1 <= b.
  {
    ipso (Bin0.order.succession 0%b0 (Bin0.Positive &b) (positivity &b)).
  }
  ipso (Bin0.subtraction.saturating.specification &one).
Qed.

(* limit.strictness *)
Theorem strictness : forall (b : Bin) . Bin0.saturating_sub b 1 < b.
Proof.
  intro b.
  let proof e := decomposition &b.
  leibniz
    (Bin0.addition.commutativity 1 (Bin0.saturating_sub (Bin0.Positive &b) 1))
    in &e.
  simpl Bin0.LessThan in |- *.
  exists Bin.One.
  ipso &e.
Qed.

(* limit.boundedness *)
Theorem boundedness
  : forall (x : Bin0) (b : Bin) . x < b -> x <= Bin0.saturating_sub b 1.
Proof.
  intros x b h.
  let proof step := Bin0.order.succession &x (Bin0.Positive &b) &h.
  leibniz (Bin0.addition.commutativity &x 1) in &step.
  lemma shifted : 1 + x <= 1 + Bin0.saturating_sub b 1.
  {
    leibniz (decomposition &b) in |- *.
    ipso &step.
  }
  ipso
    (Bin0.addition.order.cancellation
      1 &x (Bin0.saturating_sub (Bin0.Positive &b) 1) &shifted).
Qed.

End limit. (* limit *)

Module millisecond. (* millisecond *)

Module first. (* millisecond.first *)

(* The start of the millisecond of [u] is not after [u]. *)
(* millisecond.first.boundedness *)
Theorem boundedness
  : forall (u : Bin0) .
      microseconds_in_millisecond * (u /. microseconds_in_millisecond) <= u.
Proof.
  intro u.
  match (Bin0.division.specification &u microseconds_in_millisecond) with | e _ end.
  let proof wider :=
    Bin0.addition.right.order.extensivity
      (&u %. microseconds_in_millisecond)
      ((&u /. microseconds_in_millisecond) * microseconds_in_millisecond).
  leibniz
    (Bin0.addition.commutativity
      (&u %. microseconds_in_millisecond)
      ((&u /. microseconds_in_millisecond) * microseconds_in_millisecond))
    in &wider.
  leibniz &e in &wider.
  leibniz
    (Bin0.multiplication.commutativity
      microseconds_in_millisecond
      (&u /. microseconds_in_millisecond))
    in |- *.
  ipso &wider.
Qed.

End first. (* millisecond.first *)

Module last. (* millisecond.last *)

(* The end of the millisecond of [u] is not before [u]. *)
(* millisecond.last.boundedness *)
Theorem boundedness
  : forall (u : Bin0) .
      u
      <= microseconds_in_millisecond * (u /. microseconds_in_millisecond)
         + Bin0.saturating_sub microseconds_in_millisecond 1.
Proof.
  intro u.
  match (Bin0.division.specification &u microseconds_in_millisecond) with | e r end.
  let proof rest :=
    limit.boundedness
      (&u %. microseconds_in_millisecond)
      microseconds_in_millisecond
      &r.
  let proof wider :=
    Bin0.addition.order.monotonicity
      ((&u /. microseconds_in_millisecond) * microseconds_in_millisecond)
      (&u %. microseconds_in_millisecond)
      (Bin0.saturating_sub microseconds_in_millisecond 1)
      &rest.
  leibniz &e in &wider.
  leibniz
    (Bin0.multiplication.commutativity
      microseconds_in_millisecond
      (&u /. microseconds_in_millisecond))
    in |- *.
  ipso &wider.
Qed.

(* A microsecond field has fewer milliseconds than a second holds, so the
 * end of its millisecond is not after the last microsecond of a second.
 *)
(* millisecond.last.limit *)
Theorem limit
  : forall (u : Bin0) .
      u < Time.microseconds_in_second ->
      microseconds_in_millisecond * (u /. microseconds_in_millisecond)
      + Bin0.saturating_sub microseconds_in_millisecond 1
      <= Bin0.saturating_sub Time.microseconds_in_second 1.
Proof.
  intros u h.
  (* A number below [d * b] has a quotient by [d] below [b]. *)
  lemma quotient
    : forall (m : Bin0) (d : Bin) (b : Bin0) . m < d * b -> m /. d < b.
  {
    intros m d b below.
    match (Comparable.order.strict.trichotomy (&m /. &d) &b) with
    | smaller
    | rest
    end.
    - ipso &smaller.
    - lemma over : b <= m /. d.
      {
        match &rest with | same | greater end.
        - ipso (disjoin (symm &same), _).
        - ipso (disjoin _, &greater).
      }
      let proof low := modus aequans (Bin0.division.characterization &b &m &d), &over.
      leibniz (Bin0.multiplication.commutativity &b (Bin0.Positive &d)) in &low.
      ex
        (Comparable.order.strict.irreflexivity
          _
          (Comparable.order.mixed.left.transitivity &low &below))
        quodlibet.
  }
  lemma count : u /. microseconds_in_millisecond < milliseconds_in_second.
  {
    ipso (&quotient &u microseconds_in_millisecond milliseconds_in_second &h).
  }
  let proof below :=
    Bin0.order.positional.boundedness
      microseconds_in_millisecond
      (&u /. microseconds_in_millisecond)
      milliseconds_in_second
      (Bin0.saturating_sub microseconds_in_millisecond 1)
      &count
      (PartialDateTime.limit.strictness microseconds_in_millisecond).
  ipso (PartialDateTime.limit.boundedness _ Time.microseconds_in_second &below).
Qed.

End last. (* millisecond.last *)

End millisecond. (* millisecond *)

Module microsecond. (* microsecond *)

Module first. (* microsecond.first *)

(* microsecond.first.boundedness *)
Theorem boundedness
  : forall (p : Precision) (u : Bin0) . first_microsecond p u <= u.
Proof.
  intros p u.
  simpl first_microsecond in |- *.
  ipso
    (selection.preservation
      (fun (y : Bin0) . y <= &u) Precision.Microsecond &p _ _
      (Comparable.order.reflexivity &u)
      (selection.preservation
        (fun (y : Bin0) . y <= &u) Precision.Millisecond &p _ _
        (millisecond.first.boundedness &u)
        (Bin0.order.minimum &u))).
Qed.

(* microsecond.first.monotonicity *)
Theorem monotonicity
  : forall (p1 : Precision) (p2 : Precision) (u : Bin0) .
      (p1 <= p2)%precision -> first_microsecond p1 u <= first_microsecond p2 u.
Proof.
  intros p1 p2 u finer.
  simpl first_microsecond in |- *.
  ipso
    (selection.monotonicity
      (fun (y : Bin0) . y) Precision.Microsecond &p1 &p2 _ _ _ _
      &finer
      (Comparable.order.reflexivity &u)
      (selection.monotonicity
        (fun (y : Bin0) . y) Precision.Millisecond &p1 &p2 _ _ _ _
        &finer
        (Comparable.order.reflexivity _)
        (Comparable.order.reflexivity 0%b0)
        (Bin0.order.minimum _))
      (selection.preservation
        (fun (y : Bin0) . y <= &u) Precision.Millisecond &p1 _ _
        (millisecond.first.boundedness &u)
        (Bin0.order.minimum &u))).
Qed.

End first. (* microsecond.first *)

Module last. (* microsecond.last *)

(* microsecond.last.boundedness *)
Theorem boundedness
  : forall (p : Precision) (u : Bin0) .
      u < Time.microseconds_in_second -> u <= last_microsecond p u.
Proof.
  intros p u h.
  simpl last_microsecond in |- *.
  ipso
    (selection.preservation
      (fun (y : Bin0) . &u <= y) Precision.Microsecond &p _ _
      (Comparable.order.reflexivity &u)
      (selection.preservation
        (fun (y : Bin0) . &u <= y) Precision.Millisecond &p _ _
        (millisecond.last.boundedness &u)
        (limit.boundedness &u Time.microseconds_in_second &h))).
Qed.

(* microsecond.last.validity *)
Theorem validity
  : forall (p : Precision) (u : Bin0) .
      u < Time.microseconds_in_second ->
      last_microsecond p u < Time.microseconds_in_second.
Proof.
  intros p u h.
  simpl last_microsecond in |- *.
  ipso
    (selection.preservation
      (fun (y : Bin0) . y < Time.microseconds_in_second) Precision.Microsecond &p _ _
      &h
      (selection.preservation
        (fun (y : Bin0) . y < Time.microseconds_in_second) Precision.Millisecond &p _ _
        (Comparable.order.mixed.left.transitivity
          (millisecond.last.limit &u &h)
          (limit.strictness Time.microseconds_in_second))
        (limit.strictness Time.microseconds_in_second))).
Qed.

(* microsecond.last.antitonicity *)
Theorem antitonicity
  : forall (p1 : Precision) (p2 : Precision) (u : Bin0) .
      (p1 <= p2)%precision ->
      u < Time.microseconds_in_second ->
      last_microsecond p2 u <= last_microsecond p1 u.
Proof.
  intros p1 p2 u finer h.
  simpl last_microsecond in |- *.
  ipso
    (selection.antitonicity
      (fun (y : Bin0) . y) Precision.Microsecond &p1 &p2 _ _ _ _
      &finer
      (Comparable.order.reflexivity &u)
      (selection.antitonicity
        (fun (y : Bin0) . y) Precision.Millisecond &p1 &p2 _ _ _ _
        &finer
        (Comparable.order.reflexivity _)
        (Comparable.order.reflexivity _)
        (millisecond.last.limit &u &h))
      (selection.preservation
        (fun (y : Bin0) . &u <= y) Precision.Millisecond &p1 _ _
        (millisecond.last.boundedness &u)
        (limit.boundedness &u Time.microseconds_in_second &h))).
Qed.

End last. (* microsecond.last *)

End microsecond. (* microsecond *)

Module date. (* date *)

Module first. (* date.first *)

(* date.first.boundedness *)
Theorem boundedness
  : forall (p : Precision) (d : Date) .
      Date.day_number (first_date p d) <= Date.day_number d.
Proof.
  intros p d.
  simpl first_date in |- *.
  ipso
    (selection.preservation
      (fun (x : Date) . Date.day_number x <= Date.day_number &d)
      Precision.Day &p _ _
      (Comparable.order.reflexivity (Date.day_number &d))
      (selection.preservation
        (fun (x : Date) . Date.day_number x <= Date.day_number &d)
        Precision.Month &p _ _
        (Date.first.month.order &d)
        (Date.first.year.order &d))).
Qed.

(* The first day of the year is not after the first day of the month. *)
(* date.first.monotonicity *)
Theorem monotonicity
  : forall (p1 : Precision) (p2 : Precision) (d : Date) .
      (p1 <= p2)%precision ->
      Date.day_number (first_date p1 d) <= Date.day_number (first_date p2 d).
Proof.
  intros p1 p2 d finer.
  lemma years
    : Date.day_number (Date.first_day_of_year d)
      <= Date.day_number (Date.first_day_of_month d).
  {
    leibniz (Date.first.year.decomposition &d), (Date.first.month.decomposition &d) in |- *.
    let proof wider :=
      Bin0.addition.right.order.extensivity
        (Date.days_before_month (Date.year &d) (Date.month &d))
        (Date.days_before_year (Date.year &d)).
    leibniz
      (Bin0.addition.commutativity
        (Date.days_before_month (Date.year &d) (Date.month &d))
        (Date.days_before_year (Date.year &d)))
      in &wider.
    ipso &wider.
  }
  simpl first_date in |- *.
  ipso
    (selection.monotonicity
      Date.day_number Precision.Day &p1 &p2 _ _ _ _
      &finer
      (Comparable.order.reflexivity (Date.day_number &d))
      (selection.monotonicity
        Date.day_number Precision.Month &p1 &p2 _ _ _ _
        &finer
        (Comparable.order.reflexivity _)
        (Comparable.order.reflexivity _)
        &years)
      (selection.preservation
        (fun (x : Date) . Date.day_number x <= Date.day_number &d)
        Precision.Month &p1 _ _
        (Date.first.month.order &d)
        (Date.first.year.order &d))).
Qed.

(* date.first.year *)
Theorem year
  : forall (p : Precision) (d : Date) . Date.year (first_date p d) = Date.year d.
Proof.
  intros p d.
  match (Date.first.month.specification &d) with | of_month _ end.
  match (Date.first.year.specification &d) with | of_year _ end.
  simpl first_date in |- *.
  ipso
    (selection.preservation
      (fun (x : Date) . Date.year x = Date.year &d)
      Precision.Day &p _ _
      (refl (Date.year &d))
      (selection.preservation
        (fun (x : Date) . Date.year x = Date.year &d)
        Precision.Month &p _ _
        &of_month
        &of_year)).
Qed.

End first. (* date.first *)

Module last. (* date.last *)

(* date.last.boundedness *)
Theorem boundedness
  : forall (p : Precision) (d : Date) .
      Date.day_number d <= Date.day_number (last_date p d).
Proof.
  intros p d.
  simpl last_date in |- *.
  ipso
    (selection.preservation
      (fun (x : Date) . Date.day_number &d <= Date.day_number x)
      Precision.Day &p _ _
      (Comparable.order.reflexivity (Date.day_number &d))
      (selection.preservation
        (fun (x : Date) . Date.day_number &d <= Date.day_number x)
        Precision.Month &p _ _
        (Date.last.month.order &d)
        (Date.last.year.order &d))).
Qed.

(* The last day of the month is in the year of the date, so it is not after
 * the last day of that year.
 *)
(* date.last.antitonicity *)
Theorem antitonicity
  : forall (p1 : Precision) (p2 : Precision) (d : Date) .
      (p1 <= p2)%precision ->
      Date.day_number (last_date p2 d) <= Date.day_number (last_date p1 d).
Proof.
  intros p1 p2 d finer.
  lemma months
    : Date.day_number (Date.last_day_of_month d)
      <= Date.day_number (Date.last_day_of_year d).
  {
    let proof step := Date.last.year.order (Date.last_day_of_month &d).
    match (Date.last.month.specification &d) with | of_month _ end.
    let proof e := Date.last.year.decomposition (Date.last_day_of_month &d).
    leibniz &of_month in &e.
    leibniz <- (Date.last.year.decomposition &d) in &e.
    match
      (Bin0.addition.cancellation
        (Date.day_number (Date.last_day_of_year (Date.last_day_of_month &d)))
        1
        (Date.day_number (Date.last_day_of_year &d)))
    with
    | _ right
    end.
    leibniz (&right &e) in &step.
    ipso &step.
  }
  simpl last_date in |- *.
  ipso
    (selection.antitonicity
      Date.day_number Precision.Day &p1 &p2 _ _ _ _
      &finer
      (Comparable.order.reflexivity (Date.day_number &d))
      (selection.antitonicity
        Date.day_number Precision.Month &p1 &p2 _ _ _ _
        &finer
        (Comparable.order.reflexivity _)
        (Comparable.order.reflexivity _)
        &months)
      (selection.preservation
        (fun (x : Date) . Date.day_number &d <= Date.day_number x)
        Precision.Month &p1 _ _
        (Date.last.month.order &d)
        (Date.last.year.order &d))).
Qed.

(* date.last.year *)
Theorem year
  : forall (p : Precision) (d : Date) . Date.year (last_date p d) = Date.year d.
Proof.
  intros p d.
  match (Date.last.month.specification &d) with | of_month _ end.
  match (Date.last.year.specification &d) with | of_year _ end.
  simpl last_date in |- *.
  ipso
    (selection.preservation
      (fun (x : Date) . Date.year x = Date.year &d)
      Precision.Day &p _ _
      (refl (Date.year &d))
      (selection.preservation
        (fun (x : Date) . Date.year x = Date.year &d)
        Precision.Month &p _ _
        &of_month
        &of_year)).
Qed.

End last. (* date.last *)

End date. (* date *)

Module time. (* time *)

Module first. (* time.first *)

(* Every chosen field is below its bound, so [Time.make] answers [Some], and
 * what it answers is [first_time].
 *)
(* time.first.construction *)
Theorem construction
  : forall (p : Precision) (t : Time) .
      Time.make
        (select Precision.Hour p (Time.hour t) 0%b0)
        (select Precision.Minute p (Time.minute t) 0%b0)
        (select Precision.Second p (Time.second t) 0%b0)
        (first_microsecond p (Time.microsecond t))
      = Some (first_time p t).
Proof.
  intros p t.
  match (Time.field.boundedness &t) with | rest bu end.
  match &rest with | rest' bs end.
  match &rest' with | bh bm end.
  lemma fields
    : ((select Precision.Hour p (Time.hour t) 0%b0 < Time.hours_in_day
        /\ select Precision.Minute p (Time.minute t) 0%b0 < Time.minutes_in_hour)
       /\ select Precision.Second p (Time.second t) 0%b0 < Time.seconds_in_minute)
      /\ first_microsecond p (Time.microsecond t) < Time.microseconds_in_second.
  {
    ipso
      (conjoin
        (conjoin
          (conjoin
            (selection.preservation
              (fun (y : Bin0) . y < Time.hours_in_day) Precision.Hour &p _ _
              &bh
              (limit.positivity Time.hours_in_day)),
            (selection.preservation
              (fun (y : Bin0) . y < Time.minutes_in_hour) Precision.Minute &p _ _
              &bm
              (limit.positivity Time.minutes_in_hour))),
          (selection.preservation
            (fun (y : Bin0) . y < Time.seconds_in_minute) Precision.Second &p _ _
            &bs
            (limit.positivity Time.seconds_in_minute))),
        (Comparable.order.mixed.left.transitivity
          (microsecond.first.boundedness &p (Time.microsecond &t))
          &bu)).
  }
  match (modus aequans (Time.construction.specification _ _ _ _), &fields) with
  | made e
  end.
  simpl first_time in |- *.
  leibniz &e in |- *.
  simpl Option.unwrap_or in |- *.
  quod idem est.
Qed.

(* time.first.boundedness *)
Theorem boundedness
  : forall (p : Precision) (t : Time) . (first_time p t <= t)%time.
Proof.
  intros p t.
  ipso
    (Time.construction.monotonicity
      _ _ _ _ _ _ _ _
      (first_time &p &t)
      &t
      (construction &p &t)
      (Time.field.reconstruction &t)
      (selection.preservation
        (fun (y : Bin0) . y <= Time.hour &t) Precision.Hour &p _ _
        (Comparable.order.reflexivity _)
        (Bin0.order.minimum _))
      (selection.preservation
        (fun (y : Bin0) . y <= Time.minute &t) Precision.Minute &p _ _
        (Comparable.order.reflexivity _)
        (Bin0.order.minimum _))
      (selection.preservation
        (fun (y : Bin0) . y <= Time.second &t) Precision.Second &p _ _
        (Comparable.order.reflexivity _)
        (Bin0.order.minimum _))
      (microsecond.first.boundedness &p (Time.microsecond &t))).
Qed.

(* time.first.monotonicity *)
Theorem monotonicity
  : forall (p1 : Precision) (p2 : Precision) (t : Time) .
      (p1 <= p2)%precision -> (first_time p1 t <= first_time p2 t)%time.
Proof.
  intros p1 p2 t finer.
  ipso
    (Time.construction.monotonicity
      _ _ _ _ _ _ _ _
      (first_time &p1 &t)
      (first_time &p2 &t)
      (construction &p1 &t)
      (construction &p2 &t)
      (selection.monotonicity
        (fun (y : Bin0) . y) Precision.Hour &p1 &p2 _ _ _ _
        &finer
        (Comparable.order.reflexivity _)
        (Comparable.order.reflexivity _)
        (Bin0.order.minimum _))
      (selection.monotonicity
        (fun (y : Bin0) . y) Precision.Minute &p1 &p2 _ _ _ _
        &finer
        (Comparable.order.reflexivity _)
        (Comparable.order.reflexivity _)
        (Bin0.order.minimum _))
      (selection.monotonicity
        (fun (y : Bin0) . y) Precision.Second &p1 &p2 _ _ _ _
        &finer
        (Comparable.order.reflexivity _)
        (Comparable.order.reflexivity _)
        (Bin0.order.minimum _))
      (microsecond.first.monotonicity &p1 &p2 (Time.microsecond &t) &finer)).
Qed.

(* At the finest precision every field is read, and the fields of a time
 * make that time.
 *)
(* time.first.identity *)
Theorem identity : forall (t : Time) . first_time Precision.Microsecond t = t.
Proof.
  intro t.
  lemma same
    : Option.unwrap_or
        t
        (Time.make (Time.hour t) (Time.minute t) (Time.second t) (Time.microsecond t))
      = t.
  {
    leibniz (Time.field.reconstruction &t) in |- *.
    ipso (Identity.reflexivity _).
  }
  ipso &same.
Qed.

End first. (* time.first *)

Module last. (* time.last *)

(* time.last.construction *)
Theorem construction
  : forall (p : Precision) (t : Time) .
      Time.make
        (select Precision.Hour p (Time.hour t) (Bin0.saturating_sub Time.hours_in_day 1))
        (select
          Precision.Minute p (Time.minute t) (Bin0.saturating_sub Time.minutes_in_hour 1))
        (select
          Precision.Second p (Time.second t)
          (Bin0.saturating_sub Time.seconds_in_minute 1))
        (last_microsecond p (Time.microsecond t))
      = Some (last_time p t).
Proof.
  intros p t.
  match (Time.field.boundedness &t) with | rest bu end.
  match &rest with | rest' bs end.
  match &rest' with | bh bm end.
  lemma fields
    : ((select Precision.Hour p (Time.hour t) (Bin0.saturating_sub Time.hours_in_day 1)
        < Time.hours_in_day
        /\ select
             Precision.Minute p (Time.minute t)
             (Bin0.saturating_sub Time.minutes_in_hour 1)
           < Time.minutes_in_hour)
       /\ select
            Precision.Second p (Time.second t)
            (Bin0.saturating_sub Time.seconds_in_minute 1)
          < Time.seconds_in_minute)
      /\ last_microsecond p (Time.microsecond t) < Time.microseconds_in_second.
  {
    ipso
      (conjoin
        (conjoin
          (conjoin
            (selection.preservation
              (fun (y : Bin0) . y < Time.hours_in_day) Precision.Hour &p _ _
              &bh
              (limit.strictness Time.hours_in_day)),
            (selection.preservation
              (fun (y : Bin0) . y < Time.minutes_in_hour) Precision.Minute &p _ _
              &bm
              (limit.strictness Time.minutes_in_hour))),
          (selection.preservation
            (fun (y : Bin0) . y < Time.seconds_in_minute) Precision.Second &p _ _
            &bs
            (limit.strictness Time.seconds_in_minute))),
        (microsecond.last.validity &p (Time.microsecond &t) &bu)).
  }
  match (modus aequans (Time.construction.specification _ _ _ _), &fields) with
  | made e
  end.
  simpl last_time in |- *.
  leibniz &e in |- *.
  simpl Option.unwrap_or in |- *.
  quod idem est.
Qed.

(* time.last.boundedness *)
Theorem boundedness
  : forall (p : Precision) (t : Time) . (t <= last_time p t)%time.
Proof.
  intros p t.
  match (Time.field.boundedness &t) with | rest bu end.
  match &rest with | rest' bs end.
  match &rest' with | bh bm end.
  ipso
    (Time.construction.monotonicity
      _ _ _ _ _ _ _ _
      &t
      (last_time &p &t)
      (Time.field.reconstruction &t)
      (construction &p &t)
      (selection.preservation
        (fun (y : Bin0) . Time.hour &t <= y) Precision.Hour &p _ _
        (Comparable.order.reflexivity _)
        (limit.boundedness (Time.hour &t) Time.hours_in_day &bh))
      (selection.preservation
        (fun (y : Bin0) . Time.minute &t <= y) Precision.Minute &p _ _
        (Comparable.order.reflexivity _)
        (limit.boundedness (Time.minute &t) Time.minutes_in_hour &bm))
      (selection.preservation
        (fun (y : Bin0) . Time.second &t <= y) Precision.Second &p _ _
        (Comparable.order.reflexivity _)
        (limit.boundedness (Time.second &t) Time.seconds_in_minute &bs))
      (microsecond.last.boundedness &p (Time.microsecond &t) &bu)).
Qed.

(* time.last.antitonicity *)
Theorem antitonicity
  : forall (p1 : Precision) (p2 : Precision) (t : Time) .
      (p1 <= p2)%precision -> (last_time p2 t <= last_time p1 t)%time.
Proof.
  intros p1 p2 t finer.
  match (Time.field.boundedness &t) with | rest bu end.
  match &rest with | rest' bs end.
  match &rest' with | bh bm end.
  ipso
    (Time.construction.monotonicity
      _ _ _ _ _ _ _ _
      (last_time &p2 &t)
      (last_time &p1 &t)
      (construction &p2 &t)
      (construction &p1 &t)
      (selection.antitonicity
        (fun (y : Bin0) . y) Precision.Hour &p1 &p2 _ _ _ _
        &finer
        (Comparable.order.reflexivity _)
        (Comparable.order.reflexivity _)
        (limit.boundedness (Time.hour &t) Time.hours_in_day &bh))
      (selection.antitonicity
        (fun (y : Bin0) . y) Precision.Minute &p1 &p2 _ _ _ _
        &finer
        (Comparable.order.reflexivity _)
        (Comparable.order.reflexivity _)
        (limit.boundedness (Time.minute &t) Time.minutes_in_hour &bm))
      (selection.antitonicity
        (fun (y : Bin0) . y) Precision.Second &p1 &p2 _ _ _ _
        &finer
        (Comparable.order.reflexivity _)
        (Comparable.order.reflexivity _)
        (limit.boundedness (Time.second &t) Time.seconds_in_minute &bs))
      (microsecond.last.antitonicity &p1 &p2 (Time.microsecond &t) &finer &bu)).
Qed.

(* time.last.identity *)
Theorem identity : forall (t : Time) . last_time Precision.Microsecond t = t.
Proof.
  intro t.
  lemma same
    : Option.unwrap_or
        t
        (Time.make (Time.hour t) (Time.minute t) (Time.second t) (Time.microsecond t))
      = t.
  {
    leibniz (Time.field.reconstruction &t) in |- *.
    ipso (Identity.reflexivity _).
  }
  ipso &same.
Qed.

End last. (* time.last *)

End time. (* time *)

Module first. (* first *)

(* The chosen date is in the year of the civil time and the offset is its
 * own, so the three are valid, [CivilTime.make] answers [Some], and what it
 * answers is [first].
 *)
(* first.construction *)
Theorem construction
  : forall (x : PartialDateTime) .
      CivilTime.make
        (first_date (precision x) (CivilTime.date (civil_time x)))
        (first_time (precision x) (CivilTime.time (civil_time x)))
        (CivilTime.offset (civil_time x))
      = Some (PartialDateTime.first x).
Proof.
  intro x.
  match &x with | introduction p c end.
  lemma valid
    : Assert (CivilTime.is_valid (first_date p (CivilTime.date c)) (CivilTime.offset c)).
  {
    match &c with | introduction d t o a end.
    simpl CivilTime.date, CivilTime.offset in |- *.
    simpl CivilTime.is_valid in &a |- *.
    leibniz (date.first.year &p &d) in |- *.
    ipso &a.
  }
  match
    (modus aequans
      (CivilTime.construction.specification
        (first_date &p (CivilTime.date &c))
        (first_time &p (CivilTime.time &c))
        (CivilTime.offset &c)),
      &valid)
  with
  | made e
  end.
  simpl PartialDateTime.first, precision, civil_time in |- *.
  leibniz &e in |- *.
  simpl Option.unwrap_or in |- *.
  quod idem est.
Qed.

End first. (* first *)

Module last. (* last *)

(* last.construction *)
Theorem construction
  : forall (x : PartialDateTime) .
      CivilTime.make
        (last_date (precision x) (CivilTime.date (civil_time x)))
        (last_time (precision x) (CivilTime.time (civil_time x)))
        (CivilTime.offset (civil_time x))
      = Some (PartialDateTime.last x).
Proof.
  intro x.
  match &x with | introduction p c end.
  lemma valid
    : Assert (CivilTime.is_valid (last_date p (CivilTime.date c)) (CivilTime.offset c)).
  {
    match &c with | introduction d t o a end.
    simpl CivilTime.date, CivilTime.offset in |- *.
    simpl CivilTime.is_valid in &a |- *.
    leibniz (date.last.year &p &d) in |- *.
    ipso &a.
  }
  match
    (modus aequans
      (CivilTime.construction.specification
        (last_date &p (CivilTime.date &c))
        (last_time &p (CivilTime.time &c))
        (CivilTime.offset &c)),
      &valid)
  with
  | made e
  end.
  simpl PartialDateTime.last, precision, civil_time in |- *.
  leibniz &e in |- *.
  simpl Option.unwrap_or in |- *.
  quod idem est.
Qed.

End last. (* last *)

Module instant. (* instant *)

(* The civil time of the value is one of those it stands for. *)
(* instant.completion *)
Theorem completion
  : forall (x : PartialDateTime) .
      Instant.Completion (PartialDateTime.instant x) (CivilTime.chronon (civil_time x)).
Proof.
  intro x.
  match (CivilTime.construction.inversion _ _ _ _ (first.construction &x)) with
  | first_fields first_offset
  end.
  match &first_fields with | first_day first_clock end.
  match (CivilTime.construction.inversion _ _ _ _ (last.construction &x)) with
  | last_fields last_offset
  end.
  match &last_fields with | last_day last_clock end.
  simpl Instant.Completion in |- *.
  divide et impera.
  - lemma days
      : Date.day_number (CivilTime.date (PartialDateTime.first x))
        <= Date.day_number (CivilTime.date (civil_time x)).
    {
      leibniz &first_day in |- *.
      ipso (date.first.boundedness _ _).
    }
    lemma times
      : (CivilTime.time (PartialDateTime.first x) <= CivilTime.time (civil_time x))%time.
    {
      leibniz &first_clock in |- *.
      ipso (time.first.boundedness _ _).
    }
    ipso
      (CivilTime.chronon.monotonicity
        (PartialDateTime.first &x) (civil_time &x) &first_offset &days &times).
  - lemma days
      : Date.day_number (CivilTime.date (civil_time x))
        <= Date.day_number (CivilTime.date (PartialDateTime.last x)).
    {
      leibniz &last_day in |- *.
      ipso (date.last.boundedness _ _).
    }
    lemma times
      : (CivilTime.time (civil_time x) <= CivilTime.time (PartialDateTime.last x))%time.
    {
      leibniz &last_clock in |- *.
      ipso (time.last.boundedness _ _).
    }
    ipso
      (CivilTime.chronon.monotonicity
        (civil_time &x) (PartialDateTime.last &x) (symm &last_offset) &days &times).
Qed.

(* instant.validity *)
Theorem validity
  : forall (x : PartialDateTime) .
      Instant.is_valid (PartialDateTime.instant x) = true.
Proof.
  intro x.
  match (completion &x) with | lower upper end.
  ipso
    (modus aequans
      (Comparable.order.reflection
        (CivilTime.chronon (PartialDateTime.first &x))
        (CivilTime.chronon (PartialDateTime.last &x))),
      (Comparable.order.transitivity _ _ _ &lower &upper)).
Qed.

(* At the precision [Microsecond] every field is read, so the value stands
 * for one civil time, its own.
 *)
(* instant.determinacy *)
Theorem determinacy
  : forall (x : PartialDateTime) .
      precision x = Precision.Microsecond ->
      Instant.is_determinate (PartialDateTime.instant x) = true.
Proof.
  intro x.
  match &x with | introduction p c end.
  simpl precision in |- *.
  intro e.
  leibniz &e in |- *.
  lemma start
    : PartialDateTime.first (PartialDateTime.introduction Precision.Microsecond c) = c.
  {
    lemma same
      : Option.unwrap_or
          c
          (CivilTime.make
            (CivilTime.date c)
            (first_time Precision.Microsecond (CivilTime.time c))
            (CivilTime.offset c))
        = c.
    {
      leibniz (time.first.identity (CivilTime.time &c)) in |- *.
      leibniz (CivilTime.construction.reconstruction &c) in |- *.
      ipso (Identity.reflexivity _).
    }
    ipso &same.
  }
  lemma finish
    : PartialDateTime.last (PartialDateTime.introduction Precision.Microsecond c) = c.
  {
    lemma same
      : Option.unwrap_or
          c
          (CivilTime.make
            (CivilTime.date c)
            (last_time Precision.Microsecond (CivilTime.time c))
            (CivilTime.offset c))
        = c.
    {
      leibniz (time.last.identity (CivilTime.time &c)) in |- *.
      leibniz (CivilTime.construction.reconstruction &c) in |- *.
      ipso (Identity.reflexivity _).
    }
    ipso &same.
  }
  simpl Instant.is_determinate, PartialDateTime.instant in |- *.
  simpl Instant.earliest, Instant.latest in |- *.
  leibniz &start, &finish in |- *.
  ipso
    (modus aequans
      (Comparable.comparison.equality.reflection
        (CivilTime.chronon &c)
        (CivilTime.chronon &c)),
      (refl (CivilTime.chronon &c))).
Qed.

End instant. (* instant *)

Module truncation. (* truncation *)

(* truncation.precision *)
Theorem precision
  : forall (q : Precision) (x : PartialDateTime) .
      PartialDateTime.precision (truncate q x)
      = Comparable.min Precision.compare q (PartialDateTime.precision x).
Proof.
  intros q x.
  ipso (Identity.reflexivity _).
Qed.

(* Writing a value to a coarser precision widens its instant: each field
 * that is no longer read goes to its least in [first] and to its greatest in
 * [last].
 *)
(* truncation.refinement *)
Theorem refinement
  : forall (q : Precision) (x : PartialDateTime) .
      Instant.Refines
        (PartialDateTime.instant x)
        (PartialDateTime.instant (truncate q x)).
Proof.
  intros q x.
  let proof finer := Comparable.minimum.right.projection &q (PartialDateTime.precision &x).
  match (CivilTime.construction.inversion _ _ _ _ (first.construction &x)) with
  | fine_first fine_first_offset
  end.
  match &fine_first with | fine_first_day fine_first_clock end.
  match (CivilTime.construction.inversion _ _ _ _ (last.construction &x)) with
  | fine_last fine_last_offset
  end.
  match &fine_last with | fine_last_day fine_last_clock end.
  match
    (CivilTime.construction.inversion _ _ _ _ (first.construction (truncate &q &x)))
  with
  | coarse_first coarse_first_offset
  end.
  match &coarse_first with | coarse_first_day coarse_first_clock end.
  match
    (CivilTime.construction.inversion _ _ _ _ (last.construction (truncate &q &x)))
  with
  | coarse_last coarse_last_offset
  end.
  match &coarse_last with | coarse_last_day coarse_last_clock end.
  simpl Instant.Refines in |- *.
  divide et impera.
  - lemma offsets
      : CivilTime.offset (PartialDateTime.first (truncate q x))
        = CivilTime.offset (PartialDateTime.first x).
    {
      leibniz &coarse_first_offset, &fine_first_offset in |- *.
      ipso (Identity.reflexivity _).
    }
    lemma days
      : Date.day_number (CivilTime.date (PartialDateTime.first (truncate q x)))
        <= Date.day_number (CivilTime.date (PartialDateTime.first x)).
    {
      leibniz &coarse_first_day, &fine_first_day in |- *.
      ipso (date.first.monotonicity _ _ _ &finer).
    }
    lemma times
      : (CivilTime.time (PartialDateTime.first (truncate q x))
         <= CivilTime.time (PartialDateTime.first x))%time.
    {
      leibniz &coarse_first_clock, &fine_first_clock in |- *.
      ipso (time.first.monotonicity _ _ _ &finer).
    }
    ipso
      (CivilTime.chronon.monotonicity
        (PartialDateTime.first (truncate &q &x))
        (PartialDateTime.first &x)
        &offsets &days &times).
  - lemma offsets
      : CivilTime.offset (PartialDateTime.last x)
        = CivilTime.offset (PartialDateTime.last (truncate q x)).
    {
      leibniz &coarse_last_offset, &fine_last_offset in |- *.
      ipso (Identity.reflexivity _).
    }
    lemma days
      : Date.day_number (CivilTime.date (PartialDateTime.last x))
        <= Date.day_number (CivilTime.date (PartialDateTime.last (truncate q x))).
    {
      leibniz &coarse_last_day, &fine_last_day in |- *.
      ipso (date.last.antitonicity _ _ _ &finer).
    }
    lemma times
      : (CivilTime.time (PartialDateTime.last x)
         <= CivilTime.time (PartialDateTime.last (truncate q x)))%time.
    {
      leibniz &coarse_last_clock, &fine_last_clock in |- *.
      ipso (time.last.antitonicity _ _ _ &finer).
    }
    ipso
      (CivilTime.chronon.monotonicity
        (PartialDateTime.last &x)
        (PartialDateTime.last (truncate &q &x))
        &offsets &days &times).
Qed.

End truncation. (* truncation *)

End PartialDateTime. (* PartialDateTime *)

Abbreviation PartialDateTime := PartialDateTime.T.
