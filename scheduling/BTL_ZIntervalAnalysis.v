(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*              David Monniaux, CNRS, VERIMAG                          *)
(*                                                                     *)
(* *********************************************************************)

Require Import BTL BTL_AnalysisLib ZIntervalAnalysis ZIntervalDomain.

Module AAD := ZIntervalAADomain BTL_IRspec.
Module AA  := BTL_AbstractAnalysis AAD.
Definition analyze : function -> Maps.PMap.t (option aenv) := AA.analyze tt.
