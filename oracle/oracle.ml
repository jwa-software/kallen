(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

(* The oracle evaluates queries about intervals with the code extracted from
   the proofs. It reads one query on each line of the standard input and
   writes one result on a line of the standard output, so another program
   can compare its own results with these.

   A chronon is written as an integer, an instant as its earliest and its
   latest chronon, an interval as its lower and its upper end, and a key as
   its hull and its kernel. *)

open KAllen

(* A query that has no result. The message goes out on the line of
   the result, after "error: ". *)
exception Refusal of string

let refuse message = raise (Refusal message)

(* The extracted numbers are structures, not OCaml integers; these
   conversions stand at the border and are the only arithmetic here that no
   proof covers. A binary number carries its bits, the lowest outermost. *)
let rec bin k =
  if k = 1
  then Bin.One
  else if k mod 2 = 0
  then Bin.Coq_b0 (bin (k / 2))
  else Bin.Coq_b1 (bin (k / 2))
;;

let bin0 k = if k = 0 then Bin0.Zero else Bin0.Positive (bin k)

let signed_bin k =
  if k = 0
  then SignedBin.Zero
  else if k > 0
  then SignedBin.Positive (bin k)
  else SignedBin.Negative (bin (-k))
;;

let rec int_of_bin = function
  | Bin.One -> 1
  | Bin.Coq_b0 b -> 2 * int_of_bin b
  | Bin.Coq_b1 b -> (2 * int_of_bin b) + 1
;;

let int_of_signed_bin = function
  | SignedBin.Zero -> 0
  | SignedBin.Positive p -> int_of_bin p
  | SignedBin.Negative p -> -int_of_bin p
;;

(* [min_int] has no negative in an OCaml integer, and [signed_bin] negates. *)
let number word =
  match int_of_string_opt word with
  | Some k when k <> min_int -> k
  | Some _ | None -> refuse ("not a number: " ^ word)
;;

let chronon word =
  match Chronon.make (Int64.from_b_signed (signed_bin (number word))) with
  | Some c -> c
  | None -> refuse ("not a chronon: " ^ word)
;;

let chronon_text c =
  string_of_int (int_of_signed_bin (Int64.to_b_signed (Chronon.value c)))
;;

let instant e l = Instant.Coq_introduction (chronon e, chronon l)
let interval e1 l1 e2 l2 = Interval.Coq_introduction (instant e1 l1, instant e2 l2)

let instant_text i =
  chronon_text (Instant.earliest i) ^ " " ^ chronon_text (Instant.latest i)
;;

let interval_text x =
  instant_text (Interval.lower_end x) ^ " " ^ instant_text (Interval.upper_end x)
;;

let key_text k = interval_text (Index.hull k) ^ " " ^ interval_text (Index.kernel k)

let kleene_text = function
  | Kleene3.Coq_true -> "true"
  | Kleene3.Coq_unknown -> "unknown"
  | Kleene3.Coq_false -> "false"
;;

let bool_text b = if b then "true" else "false"

(* The 13 relations under the names of their functions. *)
let relations =
  [ "before", Allen.Relation.Before
  ; "meets", Allen.Relation.Meets
  ; "overlaps", Allen.Relation.Overlaps
  ; "starts", Allen.Relation.Starts
  ; "during", Allen.Relation.During
  ; "finishes", Allen.Relation.Finishes
  ; "equals", Allen.Relation.Equals
  ; "after", Allen.Relation.After
  ; "met_by", Allen.Relation.MetBy
  ; "overlapped_by", Allen.Relation.OverlappedBy
  ; "started_by", Allen.Relation.StartedBy
  ; "contains", Allen.Relation.Contains
  ; "finished_by", Allen.Relation.FinishedBy
  ]
;;

(* The 16 KAllen operators under the names of their functions. *)
let operators =
  [ "before", Operator.before
  ; "same_or_before", Operator.same_or_before
  ; "meets_before", Operator.meets_before
  ; "meets", Operator.meets
  ; "overlaps", Operator.overlaps
  ; "overlaps_before", Operator.overlaps_before
  ; "overlaps_after", Operator.overlaps_after
  ; "starts", Operator.starts
  ; "ends", Operator.ends
  ; "includes", Operator.includes
  ; "properly_includes", Operator.properly_includes
  ; "after", Operator.after
  ; "same_or_after", Operator.same_or_after
  ; "meets_after", Operator.meets_after
  ; "included_in", Operator.included_in
  ; "properly_included_in", Operator.properly_included_in
  ]
;;

(* The comparisons of two date-times by precision, as CQL states them. *)
let comparisons =
  [ "equal", Cql.equal; "less", Cql.less; "less_or_equal", Cql.less_or_equal ]
;;

let precisions =
  [ "year", Precision.Year
  ; "month", Precision.Month
  ; "day", Precision.Day
  ; "hour", Precision.Hour
  ; "minute", Precision.Minute
  ; "second", Precision.Second
  ; "millisecond", Precision.Millisecond
  ; "microsecond", Precision.Microsecond
  ]
;;

let modes = [ "must_match", Index.MustMatch; "may_match", Index.MayMatch ]
let bounds = [ "closed", Interval.Closed; "open", Interval.Open ]

(* [kind] comes with its article, because "a" does not fit every kind. *)
let named kind names word =
  match List.assoc_opt word names with
  | Some value -> value
  | None -> refuse ("not " ^ kind ^ ": " ^ word)
;;

let relation_text r = fst (List.find (fun (_, value) -> value = r) relations)

(* The partial date-time of the nine numbers, [None] when they name no civil
   time: a month that does not exist, a day past the end of its month, an
   hour of 24. A number below the least value of its field has no binary
   form to pass on, so it is refused before the extracted code is asked. *)
let partial_date_time p year month day hour minute second microsecond offset =
  if
    year < 1
    || month < 1
    || day < 1
    || hour < 0
    || minute < 0
    || second < 0
    || microsecond < 0
  then None
  else (
    match Month.from_b (bin month) with
    | None -> None
    | Some m ->
      (match
         ( Date.make (bin year) m (bin day)
         , Time.make (bin0 hour) (bin0 minute) (bin0 second) (bin0 microsecond) )
       with
       | Some d, Some t ->
         (match CivilTime.make d t (signed_bin offset) with
          | Some c -> Some (PartialDateTime.Coq_introduction (p, c))
          | None -> None)
       | _ -> None))
;;

let evaluate words =
  match words with
  | [ "holds"; r; a1; a2; a3; a4; b1; b2; b3; b4 ] ->
    kleene_text
      (Allen.holds
         (named "a relation" relations r)
         (interval a1 a2 a3 a4)
         (interval b1 b2 b3 b4))
  | [ "operator"; o; a1; a2; a3; a4; b1; b2; b3; b4 ] ->
    kleene_text
      ((named "an operator" operators o) (interval a1 a2 a3 a4) (interval b1 b2 b3 b4))
  | [ "classification"; a; b; c; d ] ->
    relation_text (Allen.classification (chronon a) (chronon b) (chronon c) (chronon d))
  | [ "union"; a1; a2; a3; a4; a5; a6; a7; a8; b1; b2; b3; b4; b5; b6; b7; b8 ] ->
    key_text
      (Index.union
         (Index.Coq_introduction (interval a1 a2 a3 a4, interval a5 a6 a7 a8))
         (Index.Coq_introduction (interval b1 b2 b3 b4, interval b5 b6 b7 b8)))
  | [ "consistent"; m; r; k1; k2; k3; k4; k5; k6; k7; k8; q1; q2; q3; q4 ] ->
    bool_text
      (Index.is_consistent
         (named "a mode" modes m)
         (named "a relation" relations r)
         (Index.Coq_introduction (interval k1 k2 k3 k4, interval k5 k6 k7 k8))
         (interval q1 q2 q3 q4))
  | [ "interval"; b1; e1; l1; e2; l2; b2 ] ->
    (match
       Interval.make
         (named "a bound" bounds b1)
         (instant e1 l1)
         (instant e2 l2)
         (named "a bound" bounds b2)
     with
     | Some x -> interval_text x
     | None -> "none")
  | [ "instant"; p; year; month; day; hour; minute; second; microsecond; offset ] ->
    (match
       partial_date_time
         (named "a precision" precisions p)
         (number year)
         (number month)
         (number day)
         (number hour)
         (number minute)
         (number second)
         (number microsecond)
         (number offset)
     with
     | Some x -> instant_text (PartialDateTime.instant x)
     | None -> "none")
  | [ "compare"
    ; c
    ; p1
    ; year1
    ; month1
    ; day1
    ; hour1
    ; minute1
    ; second1
    ; microsecond1
    ; offset1
    ; p2
    ; year2
    ; month2
    ; day2
    ; hour2
    ; minute2
    ; second2
    ; microsecond2
    ; offset2
    ] ->
    (* The name is read before the two date-times, so that a name that is
       none is refused also when a date-time names no civil time. *)
    let comparison = named "a comparison" comparisons c in
    (match
       ( partial_date_time
           (named "a precision" precisions p1)
           (number year1)
           (number month1)
           (number day1)
           (number hour1)
           (number minute1)
           (number second1)
           (number microsecond1)
           (number offset1)
       , partial_date_time
           (named "a precision" precisions p2)
           (number year2)
           (number month2)
           (number day2)
           (number hour2)
           (number minute2)
           (number second2)
           (number microsecond2)
           (number offset2) )
     with
     | Some x, Some y -> kleene_text (comparison x y)
     | _ -> "none")
  | _ -> refuse "not a query"
;;

let words line = List.filter (fun word -> word <> "") (String.split_on_char ' ' line)

let () =
  try
    while true do
      let line = input_line stdin in
      print_endline
        (try evaluate (words line) with
         | Refusal message -> "error: " ^ message)
    done
  with
  | End_of_file -> ()
;;
