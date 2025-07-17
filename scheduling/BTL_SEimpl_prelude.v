(* *************************************************************)
(*                                                             *)
(*             The Chamois CompCert verified compiler          *)
(*                                                             *)
(*           Léo Gourdin        VERIMAG, UGA                   *)
(*           Benjamin Bonneau   ENS, PSL                       *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

Require Import Coqlib AST Registers Maps Memcpy.
Require Import Op OptionMonad.
Require Import BTL BTL_SEtheory BTL_SEsimuref.
Require Import BTL_SEsimplify BTL_SEsimplifyproof.
Require Import BTL_SEsimplifyMem.
Import ValueDomain.
Import Notations.
Import HConsing.
Import SvalNotations.
Import ListNotations.

Local Open Scope list_scope.
Local Open Scope option_monad_scope.
Local Open Scope impure.

(** Debug printer *)
Definition XDEBUG {A} (x:A) (k: A -> ?? pstring): ?? unit := RET tt. (* TO REMOVE DEBUG INFO *)
(*Definition XDEBUG {A} (x:A) (k: A -> ?? pstring): ?? unit := DO s <~ k x;; println ("DEBUG simu_check:" +; s). (* TO INSERT DEBUG INFO *)*)

Definition DEBUG (s: pstring): ?? unit := XDEBUG tt (fun _ => RET s).

(** * Implementation of Data-structure use in Hash-consing *)

(** Now, we build the hash-Cons value from a "hash_eq".

  Informal specification: 
    [hash_eq] must be consistent with the "hashed" constructors defined above.

  We expect that hashinfo values in the code of these "hashed" constructors verify:
    (hash_eq (hdata x) (hdata y) ~> true) <-> (hcodes x)=(hcodes y)
*)

Definition sval_hash_eq (sv1 sv2: sval): ?? bool :=
  match sv1, sv2 with
  | Sinput trg1 r1 _, Sinput trg2 r2 _ =>
      DO b1 <~ struct_eq trg1 trg2;;
      if b1
      then struct_eq r1 r2
      else RET false
  | Sop op1 lsv1 _, Sop op2 lsv2 _  =>
     DO b1 <~ phys_eq lsv1 lsv2;;
     if b1
     then struct_eq op1 op2
     else RET false
  | Sload sm1 trap1 chk1 addr1 lsv1 _, Sload sm2 trap2 chk2 addr2 lsv2 _ =>
     DO b1 <~ phys_eq lsv1 lsv2;;
     DO b2 <~ phys_eq sm1 sm2;;
     DO b3 <~ struct_eq trap1 trap2;;
     DO b4 <~ struct_eq chk1 chk2;;
     if b1 && b2 && b3 && b4
     then struct_eq addr1 addr2
     else RET false
  | Sfoldr op1 lsv1 sv0_1 _, Sfoldr op2 lsv2 sv0_2 _ =>
      DO b1 <~ phys_eq lsv1 lsv2;;
      if b1 then
        DO b2 <~ phys_eq sv0_1 sv0_2;;
        if b2 then
          struct_eq op1 op2
        else RET false
      else RET false
  | SmayUndef c0 sv0 _, SmayUndef c1 sv1 _ =>
      DO b1 <~ phys_eq c0 c1;;
      if b1
      then phys_eq sv0 sv1
      else RET false
  | Sinput _ _ _,_ | Sop _ _ _,_ | Sload _ _ _ _ _ _,_
  | Sfoldr _ _ _ _,_ | SmayUndef _ _ _, _ => RET false
  end.

Lemma sval_hash_eq_correct x y:
  WHEN sval_hash_eq x y ~> b THEN 
  b = true -> sval_set_hid x unknown_hid = sval_set_hid y unknown_hid.
Proof.
  destruct x, y; wlp_simplify; rewrite ?andb_true_iff in *; intuition auto; subst; try congruence.
Qed.
Global Opaque sval_hash_eq.
Global Hint Resolve sval_hash_eq_correct: wlp.

Definition list_sval_hash_eq (lsv1 lsv2: list_sval): ?? bool :=
  match lsv1, lsv2 with
  | Snil _, Snil _ => RET true
  | Scons sv1 lsv1' _, Scons sv2 lsv2' _  =>
     DO b <~ phys_eq lsv1' lsv2';;
     if b 
     then phys_eq sv1 sv2
     else RET false
  | Snil _,_ | Scons _ _ _, _=> RET false
  end.

Lemma list_sval_hash_eq_correct x y:
  WHEN list_sval_hash_eq x y ~> b THEN 
  b = true -> list_sval_set_hid x unknown_hid = list_sval_set_hid y unknown_hid.
Proof.
  destruct x, y; wlp_simplify; rewrite ?andb_true_iff in *; intuition auto; subst; try congruence.
Qed.
Global Opaque list_sval_hash_eq.
Global Hint Resolve list_sval_hash_eq_correct: wlp.

Definition smem_hash_eq (sm1 sm2: smem): ?? bool :=
  match sm1, sm2 with
  | Sinit _, Sinit _ => RET true
  | Sstore sm1 chk1 addr1 lsv1 sinfo1 sv1 _, Sstore sm2 chk2 addr2 lsv2 sinfo2 sv2 _ =>
     DO b1 <~ phys_eq lsv1 lsv2;;
     DO b2 <~ phys_eq sm1 sm2;;
     DO b3 <~ phys_eq sv1 sv2;;
     DO b4 <~ struct_eq chk1 chk2;;
     DO b5 <~ struct_eq sinfo1 sinfo2;;
     if b1 && b2 && b3 && b4 && b5
     then struct_eq addr1 addr2
     else RET false
  | Smemcpy sm1 chk1 da1 dv1 sa1 sv1 rm1 info1 _, Smemcpy sm2 chk2 da2 dv2 sa2 sv2 rm2 info2 _ =>
     DO b0 <~ phys_eq rm1 rm2;;
     DO b1 <~ phys_eq dv1 dv2;;
     DO b2 <~ phys_eq sv1 sv2;;
     DO b3 <~ phys_eq sm1 sm2;;
     DO b4 <~ struct_eq da1 da2;;
     DO b5 <~ struct_eq sa1 sa2;;
     DO b6 <~ struct_eq info1 info2;;
     if b0 && b1 && b2 && b3 && b4 && b5 && b6
     then struct_eq chk1 chk2
     else RET false
  | Sinit _,_ | Sstore _ _ _ _ _ _ _, _ | Smemcpy _ _ _ _ _ _ _ _ _, _ => RET false
  end. 

Lemma smem_hash_eq_correct x y:
  WHEN smem_hash_eq x y ~> b THEN 
  b = true -> smem_set_hid x unknown_hid = smem_set_hid y unknown_hid.
Proof.
  destruct x, y; wlp_simplify; rewrite ?andb_true_iff in *; (intuition auto); subst; try congruence.
Qed.
Global Opaque smem_hash_eq.
Global Hint Resolve smem_hash_eq_correct: wlp.

Definition okclause_hash_eq (c0 c1 : okclause): ??bool :=
  match c0, c1 with
  | OKfalse _, OKfalse _ =>
      RET true
  | OKalive sv0 _, OKalive sv1 _ =>
      phys_eq sv0 sv1
  | OKpromotableOp op0 prom0 args0 _, OKpromotableOp op1 prom1 args1 _ =>
      DO b0 <~ struct_eq op0   op1;;
      DO b1 <~ struct_eq prom0 prom1;;
      if b0 && b1
      then phys_eq args0 args1
      else RET false
  | OKpromotableCond cond0 prom0 args0 _, OKpromotableCond cond1 prom1 args1 _ =>
      DO b0 <~ struct_eq cond0 cond1;;
      DO b1 <~ struct_eq prom0 prom1;;
      if b0 && b1
      then phys_eq args0 args1
      else RET false
  | OKaddrMatch addr0 args0 aa0 _, OKaddrMatch addr1 args1 aa1 _ =>
      DO b0 <~ struct_eq addr0 addr1;;
      DO b1 <~ phys_eq args0 args1;;
      if b0 && b1
      then struct_eq aa0 aa1
      else RET false
  | OKvalidAccess perm0 chk0 addr0 args0 _, OKvalidAccess perm1 chk1 addr1 args1 _ =>
      DO b0 <~ struct_eq perm0 perm1;;
      DO b1 <~ struct_eq chk0 chk1;;
      DO b2 <~ struct_eq addr0 addr1;;
      if b0 && b1 && b2
      then phys_eq args0 args1
      else RET false
  | OKvalidMemcpy chk0 da0 dv0 sa0 sv0 info0 _, OKvalidMemcpy chk1 da1 dv1 sa1 sv1 info1 _ =>
      DO b1 <~ phys_eq dv0 dv1;;
      DO b2 <~ phys_eq sv0 sv1;;
      DO b3 <~ struct_eq da0 da1;;
      DO b4 <~ struct_eq sa0 sa1;;
      DO b5 <~ struct_eq info0 info1;;
      if b1 && b2 && b3 && b4 && b5
      then struct_eq chk0 chk1
      else RET false
  | OKfalse _, _ | OKalive _ _, _ | OKpromotableOp _ _ _ _, _ | OKpromotableCond _ _ _ _, _
  | OKaddrMatch _ _ _ _, _ | OKvalidAccess _ _ _ _ _, _ | OKvalidMemcpy _ _ _ _ _ _ _, _ => RET false
  end.

Lemma okclause_hash_eq_correct x y:
  WHEN okclause_hash_eq x y ~> b THEN b = true ->
  okclause_set_hid x unknown_hid = okclause_set_hid y unknown_hid.
Proof.
  destruct x, y; wlp_simplify; rewrite ?andb_true_iff in *; intuition auto; subst; congruence.
Qed.
Global Opaque okclause_hash_eq.
Global Hint Resolve okclause_hash_eq_correct: wlp.


Definition hSVAL: hashP sval := {| hash_eq := sval_hash_eq; get_hid:=sval_get_hid; set_hid:=sval_set_hid |}. 
Definition hLSVAL: hashP list_sval := {| hash_eq := list_sval_hash_eq; get_hid:= list_sval_get_hid; set_hid:= list_sval_set_hid |}.
Definition hSMEM: hashP smem := {| hash_eq := smem_hash_eq; get_hid:= smem_get_hid; set_hid:= smem_set_hid |}.
Definition hOKCL: hashP okclause :=
  {| hash_eq := okclause_hash_eq; get_hid:= okclause_get_hid; set_hid:= okclause_set_hid |}.

Program Definition mk_okclause_hash_params: Dict.hash_params okclause :=
 {|
    Dict.test_eq := phys_eq;
    Dict.hashing := fun (okc : okclause) => RET (okclause_get_hid okc);
    Dict.log := fun okc =>
         DO ok_name <~ string_of_hashcode (okclause_get_hid okc);;
         println ("unexpected undef behavior of hashcode:" +; (CamlStr ok_name)) |}.
Next Obligation.
  wlp_simplify.
Qed.

(** * Implementation of symbolic execution *)
Record HashConsingFcts :=
  {
    hC_sval: hashinfo sval -> ?? sval;
    hC_list_sval: hashinfo list_sval -> ?? list_sval;
    hC_smem: hashinfo smem -> ?? smem;
    hC_okclause: hashinfo okclause -> ?? okclause;
  }.

Class HashConsingHyps HCF :=
  {
    hC_sval_correct: forall s,
      WHEN HCF.(hC_sval) s ~> s' THEN forall ctx,
      sval_equiv ctx (hdata s) s';

    hC_list_sval_correct: forall lh,
      WHEN HCF.(hC_list_sval) lh ~> lh' THEN forall ctx,
      list_sval_equiv ctx (hdata lh) lh';

    hC_smem_correct: forall hm,
      WHEN HCF.(hC_smem) hm ~> hm' THEN forall ctx,
      smem_equiv ctx (hdata hm) hm';

    hC_okclause_correct: forall ho,
      WHEN HCF.(hC_okclause) ho ~> ho' THEN forall ctx,
      eval_okclauseb ctx (hdata ho) = eval_okclauseb ctx ho';
  }.

Global Hint Resolve hC_sval_correct hC_list_sval_correct hC_smem_correct hC_okclause_correct: wlp.

Section SymbolicCommon.

  Context `{HCF : HashConsingFcts}.
  Context `{HC : HashConsingHyps HCF}.
  Context `{RRULES: rrules_set}.

(** Hash consing of symbolic values *)

Definition reg_hcode := 1.
Definition op_hcode := 2.
Definition foldr_hcode := 3.
Definition load_hcode := 4.
Definition mayundef_hcode := 5.
Definition undef_code := 6.

Definition hSinput_hcodes (trg: bool) (r: reg) :=
  DO hc  <~ hash reg_hcode;;
  DO sv1 <~ hash trg;;
  DO sv2 <~ hash r;;
  RET [hc;sv1;sv2].
Extraction Inline hSinput_hcodes.

Definition hSop_hcodes (op:operation) (lsv: list_sval) :=
  DO hc <~ hash op_hcode;;
  DO sv <~ hash op;;
  RET [hc;sv;list_sval_get_hid lsv].
Extraction Inline hSop_hcodes.

Definition hSfoldr_hcodes (op: operation) (lsv: list_sval) (sv0: sval) :=
  DO hc <~ hash foldr_hcode;;
  DO sv <~ hash op;;
  RET [hc;sv;list_sval_get_hid lsv; sval_get_hid sv0].
Extraction Inline hSfoldr_hcodes.

Definition hSload_hcodes (sm: smem) (trap: trapping_mode) (chunk: memory_chunk)
  (addr: addressing) (lsv: list_sval):=
  DO hc  <~ hash load_hcode;;
  DO sv1 <~ hash trap;;
  DO sv2 <~ hash chunk;;
  DO sv3 <~ hash addr;;
  RET [hc; smem_get_hid sm; sv1; sv2; sv3; list_sval_get_hid lsv].
Extraction Inline hSload_hcodes.

Definition hSstore_hcodes (sm: smem) (chunk: memory_chunk)
  (addr: addressing) (lsv: list_sval) (si : store_info) (srce: sval) :=
  DO sv1 <~ hash chunk;;
  DO sv2 <~ hash addr;;
  DO sv3 <~ hash si;;
  RET [smem_get_hid sm; sv1; sv2; list_sval_get_hid lsv; sv3; sval_get_hid srce].
Extraction Inline hSstore_hcodes.

Definition hSmemcpy_hcodes (sm: smem) (chk: cpychunk) (da: addressing) (dv: list_sval) (sa: addressing) (sv: list_sval) (rm: smem) (info: memcpy_info) :=
      DO hc1 <~ hash chk;;
      DO hc2 <~ hash da;;
      DO hc3 <~ hash sa;;
      DO hc4 <~ hash info;;
      RET [smem_get_hid sm; hc1; list_sval_get_hid dv; list_sval_get_hid sv; smem_get_hid rm; hc2; hc3; hc4].
Extraction Inline hSmemcpy_hcodes.


Definition hSmayUndef_hcodes (okc : okclause) (sv : sval) :=
  DO hc <~ hash mayundef_hcode;;
  RET [hc; okclause_get_hid okc; sval_get_hid sv].

Definition okfalse_hcode := 1.
Definition okalive_hcode := 2.
Definition okpromotableop_hcode := 3.
Definition okpromotablecond_hcode := 4.
Definition okaddrmatch_hcode := 5.
Definition okvalidaccess_hcode := 6.

Definition hOKclause_hcodes (ok : okclause) : ?? list hashcode :=
  match ok with
  | OKfalse _ =>
      DO hc <~ hash okfalse_hcode;;
      RET [hc]
  | OKalive sv _ =>
      DO hc <~ hash okalive_hcode;;
      RET [hc; sval_get_hid sv]
  | OKpromotableOp op prom lsv _ =>
      DO hc <~ hash okpromotableop_hcode;;
      DO hc1 <~ hash op;;
      DO hc2 <~ hash prom;;
      RET [hc; hc1; hc2; list_sval_get_hid lsv]
  | OKpromotableCond cond prom lsv _ =>
      DO hc <~ hash okpromotablecond_hcode;;
      DO hc1 <~ hash cond;;
      DO hc2 <~ hash prom;;
      RET [hc; hc1; hc2; list_sval_get_hid lsv]
  | OKaddrMatch addr lsv av _ =>
      DO hc <~ hash okaddrmatch_hcode;;
      DO hc1 <~ hash av;;
      RET [hc; list_sval_get_hid lsv; hc1]
  | OKvalidAccess perm chk addr lsv _ =>
      DO hc <~ hash okvalidaccess_hcode;;
      DO hc1 <~ hash perm;;
      DO hc2 <~ hash chk;;
      DO hc3 <~ hash addr;;
      RET [hc; hc1; hc2; hc3; list_sval_get_hid lsv]
  | OKvalidMemcpy chk da dv sa sv info _ =>
      DO hc1 <~ hash chk;;
      DO hc2 <~ hash da;;
      DO hc3 <~ hash sa;;
      DO hc4 <~ hash info;;
      RET [hc1; list_sval_get_hid dv; list_sval_get_hid sv; hc2; hc3; hc4]
  end.

Definition hSnil (_: unit): ?? list_sval :=
  hC_list_sval HCF {| hdata := Snil unknown_hid; hcodes := nil |}.

Lemma hSnil_correct:
  WHEN hSnil() ~> sv THEN forall ctx,
  list_sval_equiv ctx sv (Snil unknown_hid).
Proof.
  unfold hSnil; wlp_simplify.
Qed.
Global Opaque hSnil.
Hint Resolve hSnil_correct: wlp.

Definition hScons (sv: sval) (lsv: list_sval): ?? list_sval :=
  hC_list_sval HCF
  {| hdata := Scons sv lsv unknown_hid; hcodes := [sval_get_hid sv; list_sval_get_hid lsv] |}.

Lemma hScons_correct sv1 lsv1:
  WHEN hScons sv1 lsv1 ~> lsv1' THEN forall ctx sv2 lsv2
  (ESVEQ: sval_equiv ctx sv1 sv2)
  (ELSVEQ: list_sval_equiv ctx lsv1 lsv2),
  list_sval_equiv ctx lsv1' (Scons sv2 lsv2 unknown_hid).
Proof.
  unfold hScons; wlp_simplify.
  rewrite <- ESVEQ, <- ELSVEQ.
  auto.
Qed.
Global Opaque hScons.
Hint Resolve hScons_correct: wlp.

Definition hSinput (trg:bool) (r:reg): ?? sval :=
  DO sv <~ hSinput_hcodes trg r;;
  hC_sval HCF {| hdata:=Sinput trg r unknown_hid; hcodes :=sv; |}.

Lemma hSinput_correct trg r:
  WHEN hSinput trg r ~> sv THEN forall ctx,
  sval_equiv ctx sv (Sinput trg r unknown_hid).
Proof.
  wlp_simplify.
Qed.
Global Opaque hSinput.
Hint Resolve hSinput_correct: wlp.
  
Definition hSop (op:operation) (lsv: list_sval): ?? sval :=
  DO sv <~ hSop_hcodes op lsv;;
  hC_sval HCF {| hdata:=Sop op lsv unknown_hid; hcodes :=sv |}.

Lemma hSop_fSop_correct op lsv:
  WHEN hSop op lsv ~> sv THEN forall ctx,
  sval_equiv ctx sv (fSop op lsv).
Proof.
  wlp_simplify.
Qed.
Global Opaque hSop.
Hint Resolve hSop_fSop_correct: wlp_raw.

Lemma hSop_correct op lsv1:
  WHEN hSop op lsv1 ~> sv THEN forall ctx lsv2
  (ELSVEQ: list_sval_equiv ctx lsv1 lsv2),
  sval_equiv ctx sv (Sop op lsv2 unknown_hid).
Proof.
  wlp_xsimplify ltac:(intuition eauto with wlp wlp_raw).
  rewrite <- ELSVEQ. erewrite H; eauto.
Qed.
Hint Resolve hSop_correct: wlp.

Definition hSfoldr (op: operation) (lsv: list_sval) (sv0: sval): ?? sval :=
  DO sv <~ hSfoldr_hcodes op lsv sv0;;
  hC_sval HCF {| hdata:=Sfoldr op lsv sv0 unknown_hid; hcodes := sv |}.

Lemma hSfoldr_correct op lsv1 sv0_1:
  WHEN hSfoldr op lsv1 sv0_1 ~> sv THEN forall ctx lsv2 sv0_2
  (ELSVEQ: list_sval_equiv ctx lsv1 lsv2)
  (ESVEQ: sval_equiv ctx sv0_1 sv0_2),
  sval_equiv ctx sv (Sfoldr op lsv2 sv0_2 unknown_hid).
Proof.
  wlp_simplify.
  rewrite <- ELSVEQ, <- ESVEQ.
  auto.
Qed.
Global Opaque hSfoldr.
Hint Resolve hSfoldr_correct: wlp.
  
Definition hSload (sm: smem) (trap: trapping_mode) (chunk: memory_chunk)
  (addr: addressing) (lsv: list_sval) : ?? sval :=
  DO sv <~ hSload_hcodes sm trap chunk addr lsv;;
  hC_sval HCF {| hdata := Sload sm trap chunk addr lsv unknown_hid; hcodes := sv |}.

Lemma hSload_correct sm1 trap chunk addr lsv1:
  WHEN hSload sm1 trap chunk addr lsv1 ~> sv THEN forall ctx lsv2 sm2
  (ELSVEQ: list_sval_equiv ctx lsv1 lsv2)
  (EMEQ: smem_equiv ctx sm1 sm2),
  sval_equiv ctx sv (Sload sm2 trap chunk addr lsv2 unknown_hid).
Proof.
  wlp_simplify.
  rewrite <- ELSVEQ, <- EMEQ.
  auto.
Qed.
Global Opaque hSload.
Hint Resolve hSload_correct: wlp.

Definition hSmayUndef (okc: okclause) (sv : sval): ??sval :=
  DO hc <~ hSmayUndef_hcodes okc sv;;
  hC_sval HCF {| hdata := SmayUndef okc sv unknown_hid; hcodes := hc |}.

Lemma hSmayUndef_correct okc1 sv1:
  WHEN hSmayUndef okc1 sv1 ~> sv' THEN forall ctx okc2 sv2
  (OKEQ: eval_okclauseb ctx okc1 = eval_okclauseb ctx okc2)
  (SVEQ: sval_equiv ctx sv1 sv2),
  sval_equiv ctx sv' (SmayUndef okc2 sv2 unknown_hid).
Proof.
  wlp_simplify.
  rewrite <- OKEQ, <- SVEQ.
  auto.
Qed.
Global Opaque hSmayUndef.
Hint Resolve hSmayUndef_correct: wlp.

Definition hSstore (sm: smem) (chunk: memory_chunk)
  (addr: addressing) (lsv: list_sval) (si : store_info) (srce: sval): ?? smem :=
  DO sv <~ hSstore_hcodes sm chunk addr lsv si srce;;
  hC_smem HCF {| hdata := Sstore sm chunk addr lsv si srce unknown_hid; hcodes := sv |}.

Lemma hSstore_correct sm1 chunk addr lsv1 si sv1:
  WHEN hSstore sm1 chunk addr lsv1 si sv1 ~> sm1' THEN forall ctx lsv2 sm2 sv2
  (ELSVEQ: list_sval_equiv ctx lsv1 lsv2)
  (EMEQ: smem_equiv ctx sm1 sm2)
  (ESVEQ: sval_equiv ctx sv1 sv2),
  smem_equiv ctx sm1' (Sstore sm2 chunk addr lsv2 si sv2 unknown_hid).
Proof.
  wlp_simplify.
  rewrite <- ELSVEQ, <- EMEQ, <- ESVEQ.
  auto.
Qed.
Global Opaque hSstore.
Hint Resolve hSstore_correct: wlp.

Definition hSmemcpy (sm: smem) chk (da: addressing) (dv: list_sval) (sa: addressing) (sv:list_sval) (rm: smem) info: ?? smem :=
  DO hc <~ hSmemcpy_hcodes sm chk da dv sa sv rm info;;
  hC_smem HCF {| hdata := Smemcpy sm chk da dv sa sv rm info unknown_hid; hcodes := hc |}.

Lemma hSmemcpy_correct sm1 chk da dv1 sa sv1 rm info:
  WHEN hSmemcpy sm1 chk da dv1 sa sv1 rm info ~> sm1' THEN forall ctx dv2 sv2 sm2
  (EDVEQ: list_sval_equiv ctx dv1 dv2)
  (ESVEQ: list_sval_equiv ctx sv1 sv2)
  (EMEQ: smem_equiv ctx sm1 sm2),
  smem_equiv ctx sm1' (Smemcpy sm2 chk da dv2 sa sv2 rm info unknown_hid).
Proof.
  wlp_simplify.
  rewrite <- EDVEQ, <- ESVEQ, <- EMEQ.
  auto.
Qed.
Global Opaque hSmemcpy.
Hint Resolve hSmemcpy_correct: wlp.


Definition okclause_eq (okc0 okc1 : okclause) : Prop :=
  forall ctx, eval_okclauseb ctx okc0 = eval_okclauseb ctx okc1.

Lemma okclause_eqP [ctx okc0 okc1]
  (H : okclause_eq okc0 okc1):
  eval_okclause ctx okc0 <-> eval_okclause ctx okc1.
Proof.
  rewrite <-!eval_okclauseb_iff, H; reflexivity.
Qed.

Program Definition mk_hOKclause (okc0 : hashcode -> okclause)
  : ?? { okc : okclause | okclause_eq okc (okc0 unknown_hid) } :=
  DO hc <~ hOKclause_hcodes (okc0 unknown_hid);;
  DO res <~ mk_annot (hC_okclause HCF {| hdata := okc0 unknown_hid; hcodes := hc |});;
  RET (exist _ (`res) _).
Next Obligation.
  unfold okclause_eq; symmetry.
  apply HC in H; apply H.
Qed.

Definition hOKfalse (_ : unit)
  := Eval cbv [mk_hOKclause hOKclause_hcodes] in mk_hOKclause OKfalse.
Definition hOKalive (sv : sval)
  := Eval cbv [mk_hOKclause hOKclause_hcodes] in mk_hOKclause (OKalive sv).
Definition hOKpromotableOp (op : operation) prom (sargs : list_sval)
  := Eval cbv [mk_hOKclause hOKclause_hcodes] in mk_hOKclause (OKpromotableOp op prom sargs).
Definition hOKpromotableCond (cond : condition) prom (sargs : list_sval)
  := Eval cbv [mk_hOKclause hOKclause_hcodes] in mk_hOKclause (OKpromotableCond cond prom sargs).
Definition hOKaddrMatch (addr : addressing) (lsv : list_sval) (av : aval)
  := Eval cbv [mk_hOKclause hOKclause_hcodes] in mk_hOKclause (OKaddrMatch addr lsv av).
Definition hOKvalidAccess (perm : Memtype.permission) (chunk : memory_chunk) (addr : addressing) (lsv : list_sval)
  := Eval cbv [mk_hOKclause hOKclause_hcodes] in mk_hOKclause (OKvalidAccess perm chunk addr lsv).
Definition hOKvalidMemcpy chk da dv sa sv info
  := Eval cbv [mk_hOKclause hOKclause_hcodes] in mk_hOKclause (OKvalidMemcpy chk da dv sa sv info).
Global Opaque hOKfalse hOKalive hOKpromotableOp hOKpromotableCond hOKaddrMatch hOKvalidAccess hOKvalidMemcpy.

(* Convert a "fake" hash-consed term into a "real" hash-consed term *)

Fixpoint fsval_proj sv: ?? sval :=
  DO b <~ phys_eq (sval_get_hid sv) unknown_hid;;
  if b then (* was not yet really hash-consed *)
    match sv with
    | Sinput trg r _ => 
        hSinput trg r
    | Sop op hl _ => 
        DO hl' <~ fsval_list_proj hl;;
        hSop op hl'
    | Sfoldr op hl hv _ =>
        DO hl' <~ fsval_list_proj hl;;
        DO hv' <~ fsval_proj hv;;
        hSfoldr op hl' hv'
    | Sload hm t chk addr hl _ =>
        DO hm' <~ fsmem_proj hm;;
        DO hl' <~ fsval_list_proj hl;;
        hSload hm' t chk addr hl'
    | SmayUndef okc sv hc =>
        DO okc' <~ fokclause_proj okc;;
        DO sv'  <~ fsval_proj sv;;
        hSmayUndef okc' sv'
    end
  else RET sv
with fsval_list_proj sl: ?? list_sval :=
  match sl with
  | Snil hc => 
      DO b <~ phys_eq hc unknown_hid;;
      if b then hSnil() (* was not yet really hash-consed *)
      else RET sl (* already hash-consed *)
  | Scons sv hl hc => 
      DO b <~ phys_eq hc unknown_hid;;
      if b then (* was not yet really hash-consed *)
        DO sv' <~ fsval_proj sv;;
        DO hl' <~ fsval_list_proj hl;;
        hScons sv' hl' 
      else RET sl (* already hash-consed *)
  end
with fsmem_proj sm: ??smem :=
  match sm with
  | Sinit hc =>
      (* There should be only one Sinit, created in ris_empty, we do not hash-cons it *)
      RET sm
  | Sstore sm1 chk addr hl aaddr hv hc =>
      DO b <~ phys_eq hc unknown_hid;;
      if b then (* was not yet really hash-consed *)
        DO sm1' <~ fsmem_proj sm1;;
        DO hl'  <~ fsval_list_proj hl;;
        DO hv'  <~ fsval_proj hv;;
        hSstore sm1' chk addr hl' aaddr hv'
      else RET sm (* already hash-consed *)
  | Smemcpy sm1 chk da dv sa sv rm info hc =>
      DO b <~ phys_eq hc unknown_hid;;
      if b then (* was not yet really hash-consed *)
        DO sm1' <~ fsmem_proj sm1;;
        DO dv'  <~ fsval_list_proj dv;;
        DO sv'  <~ fsval_list_proj sv;;
        DO rm'  <~ fsmem_proj rm;;
        hSmemcpy sm1' chk da dv' sa sv' rm' info
      else RET sm (* already hash-consed *)
  end
with fokclause_proj (c : okclause): ??okclause :=
  DO b <~ phys_eq (okclause_get_hid c) unknown_hid;;
  if b then (* was not yet really hash-consed *)
  match c with
  | OKfalse _ =>
      DO c' <~ hOKfalse ();;
      RET `c'
  | OKalive sv _ =>
      DO sv' <~ fsval_proj sv;;
      DO c'  <~ hOKalive sv';;
      RET `c'
  | OKpromotableOp op prom lsv _ =>
      DO lsv' <~ fsval_list_proj lsv;;
      DO c'   <~ hOKpromotableOp op prom lsv';;
      RET `c'
  | OKpromotableCond cond prom lsv _ =>
      DO lsv' <~ fsval_list_proj lsv;;
      DO c'   <~ hOKpromotableCond cond prom lsv';;
      RET `c'
  | OKaddrMatch addr lsv aa _ =>
      DO lsv' <~ fsval_list_proj lsv;;
      DO c'   <~ hOKaddrMatch addr lsv' aa;;
      RET `c'
  | OKvalidAccess perm chk addr lsv _ =>
      DO lsv' <~ fsval_list_proj lsv;;
      DO c'   <~ hOKvalidAccess perm chk addr lsv';;
      RET `c'
  | OKvalidMemcpy chk da dv sa sv info _ =>
      DO dv'  <~ fsval_list_proj dv;;
      DO sv'  <~ fsval_list_proj sv;;
      DO c'   <~ hOKvalidMemcpy chk da dv' sa sv' info;;
      RET `c'
  end
  else RET c (* already hash-consed *).

Lemma fsval_proj_correct_comb ctx:
  (forall sv,  WHEN fsval_proj sv       ~> sv'  THEN sval_equiv ctx sv sv') /\
  (forall lsv, WHEN fsval_list_proj lsv ~> lsv' THEN list_sval_equiv ctx lsv lsv') /\
  (forall sm,  WHEN fsmem_proj sm       ~> sm'  THEN smem_equiv ctx sm sm') /\
  (forall okc, WHEN fokclause_proj okc  ~> okc' THEN eval_okclauseb ctx okc = eval_okclauseb ctx okc').
Proof.
  apply sval_mut_comb;
  intros; simpl; unfold proj1_sig;
  wlp_simplify; try tauto;
  repeat (match goal with
          | x : sig _ |- _ => case x as [? ?]
          | H : _ |- _ => try (erewrite H by reflexivity); first [clear H | revert H]
          end);
  reflexivity.
Qed.

Global Opaque fsval_proj fsval_list_proj fsmem_proj fokclause_proj.

Lemma fsval_proj_correct sv:
  WHEN fsval_proj sv ~> sv' THEN forall ctx,
  sval_equiv ctx sv sv'.
Proof. do 3 intro; apply fsval_proj_correct_comb; auto. Qed.

Lemma fsval_list_proj_correct lsv:
  WHEN fsval_list_proj lsv ~> lsv' THEN forall ctx,
  list_sval_equiv ctx lsv lsv'.
Proof. do 3 intro; apply fsval_proj_correct_comb; auto. Qed.

Lemma fsmem_proj_correct sm:
  WHEN fsmem_proj sm ~> sm' THEN forall ctx,
  smem_equiv ctx sm sm'.
Proof. do 3 intro; apply fsval_proj_correct_comb; auto. Qed.

Hint Resolve fsval_proj_correct fsval_list_proj_correct fsmem_proj_correct: wlp.

Lemma okclause_proj_correct ctx c:
  WHEN fokclause_proj c ~> c' THEN
  eval_okclause ctx c <-> eval_okclause ctx c'.
Proof.
  do 2 intro.
  rewrite <-!eval_okclauseb_iff.
  ecase fsval_proj_correct_comb as (_ & _ & _ & ->); eauto.
  reflexivity.
Qed.

Fixpoint imp_map [A B] (f : A -> ??B) (l : list A) : ?? list B :=
  match l with
  | nil     => RET nil
  | x :: xs => DO y  <~ f x;;
               DO ys <~ imp_map f xs;;
               RET (y :: ys)
  end.

Lemma okclause_proj_list_correct ctx cs:
  WHEN imp_map fokclause_proj cs ~> cs' THEN
  Forall (eval_okclause ctx) cs <-> Forall (eval_okclause ctx) cs'.
Proof.
  induction cs as [|x xs IH]; simpl; wlp_seq.
  - reflexivity.
  - intros y Y ys YS; rewrite !Forall_cons_iff.
    eapply okclause_proj_correct in Y as ->.
    eapply IH in YS as ->.
    reflexivity.
Qed.

(** ** Access of registers *)

(** rem: this is a defensive check to assert
    that every value is already hash-consed. *)
(*
Definition is_hash_consed sv: ?? bool :=
  match sv with
  | Sinput _ hc
  | Sop _ _ hc
  | Sload _ _ _ _ _ hc =>
      DO b <~ phys_eq hc unknown_hid;;
      RET (negb b)
  end.
 *)

Definition hrs_sreg_get (hrs: ristate) r: ?? sval :=
   match hrs.(ris_sreg)!r with
   | None =>
       match ris_input_init hrs with
       | Some trg => hSinput trg r
       | None     => FAILWITH "hrs_sreg_get: dead variable"
       end
   | Some sv =>
       (* DO is_hc <~ is_hash_consed sv;;*) RET sv
   end.

Lemma hrs_sreg_get_spec_ris hrs r:
  WHEN hrs_sreg_get hrs r ~> hsv THEN
  exists sv, hrs r = Some sv /\
    forall ctx, sval_equiv ctx hsv sv.
Proof.
  unfold hrs_sreg_get, ris_sreg_get.
  repeat autodestruct; wlp_simplify.
Qed.
Global Opaque hrs_sreg_get.

Lemma hrs_sreg_get_spec hrs r:
  WHEN hrs_sreg_get hrs r ~> hsv THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  exists sv, sis r = Some sv /\ sval_equiv ctx hsv sv.
Proof.
  intros hsv H; intros. apply hrs_sreg_get_spec_ris in H as (? & H & ->).
  eapply ris_refines_reg_some in H as (? & ? & ->); eauto.
Qed.

Lemma hrs_sreg_get_spec_alive ctx sis hrs r
  (RR : ris_refines_ok ctx hrs sis):
  WHEN hrs_sreg_get hrs r ~> hsv THEN
  exists sv, sis r = Some sv /\ sval_equiv ctx hsv sv /\ alive (eval_sval ctx hsv).
Proof.
  intros hsv GET; eapply hrs_sreg_get_spec in GET as (sv & GET & ->); eauto.
  apply RR in GET as ALIVE.
  eauto.
Qed.

(** ** Hash-consed operations on [ireg] *)

(* [ireg] are used when applying invariants. Depending on [force_input], they refer to the state
   [hrs_old] on which the invariant is applied or to the state [hrs] where the invariant has been
   partially applied. *)

Definition hrs_ir_get hrs hrs_old ir: ?? sval :=
  if force_input ir
  then hrs_sreg_get hrs_old (regof ir)
  else hrs_sreg_get hrs     (regof ir).

Lemma hrs_ir_get_spec hrs hrs_old ir:
  WHEN hrs_ir_get hrs hrs_old ir ~> s THEN
  forall ctx sis0 sis1
  (RR0: ris_refines_ok ctx hrs_old sis0)
  (RR1: ris_refines_ok ctx hrs     sis1),
  exists sv, sis_get_ireg sis0 sis1 ir = Some sv /\ sval_equiv ctx s sv.
Proof.
  unfold hrs_ir_get, sis_get_ireg.
  case force_input; intros s GET; intros; eapply hrs_sreg_get_spec in GET; eauto.
Qed.

Global Opaque hrs_ir_get.

Fixpoint hrs_lir_get hrs hrs_old (lir: list ireg): ?? list_sval :=
  match lir with
  | nil =>
      hSnil ()
  | ir::lir =>
      DO hlsv <~ hrs_lir_get hrs hrs_old lir;;
      DO sv   <~ hrs_ir_get hrs hrs_old ir;;
      hScons sv hlsv
  end.

Lemma hrs_lir_get_spec [hrs hrs_old: ristate] [lir]
  :WHEN hrs_lir_get hrs hrs_old lir ~> hlsv THEN
  forall ctx (sis0 sis1: sistate)
  (RR0: ris_refines_ok ctx hrs_old sis0)
  (RR1: ris_refines_ok ctx hrs     sis1),
  exists lsv',
    lmap_sv (sis_get_ireg sis0 sis1) lir = Some lsv' /\
    list_sval_equiv ctx hlsv lsv'.
Proof.
  induction lir; simpl.
  - wlp_simplify.
  - wlp_seq; intros hlsv0 REC sv Hsv hlsv Hhlsv; intros; simpl.
    eapply hScons_correct in Hhlsv as ->; try reflexivity; simpl.
    eapply IHlir in REC as (? & -> & ->); eauto.
    eapply hrs_ir_get_spec in Hsv as (? & -> & ->); eauto.
Qed.

Global Opaque hrs_lir_get.

Definition hrs_lr_get hrs (lr : list reg): ?? list_sval :=
  hrs_lir_get hrs hrs (ir_input_of lr).

Lemma hrs_lr_get_spec ctx sis hrs lr
  (RR : ris_refines_ok ctx hrs sis):
  WHEN hrs_lr_get hrs lr ~> hlsv THEN
  exists lsv,
    lmap_sv sis lr = Some lsv /\
    list_sval_equiv ctx hlsv lsv.
Proof.
  intros hlsv H.
  apply hrs_lir_get_spec in H.
  destruct (H ctx sis sis RR RR) as (lsv & LMAP & EQ); eauto.
  rewrite lmap_sv_ir_input_of in LMAP.
  eauto.
Qed.

Lemma hrs_lr_get_spec_alive ctx sis hrs lr
  (RR : ris_refines_ok ctx hrs sis):
  WHEN hrs_lr_get hrs lr ~> hlsv THEN
  exists lsv,
    lmap_sv sis lr = Some lsv /\
    list_sval_equiv ctx hlsv lsv /\
    alive (eval_list_sval ctx hlsv).
Proof.
  intros hlsv GET; eapply hrs_lr_get_spec in GET as (lsv & GET & ->); eauto.
  exists lsv; repeat (split; auto).
  eapply sis_get_reg_lmap_nofail; eauto using SOK.
Qed.

Global Opaque hrs_lr_get.

Definition hrs_abarg hrs (aba: abarg reg) : ?? (addressing * list_sval) :=
  let (addr, lr) := addr_of_abarg aba in
  DO lsv <~ hrs_lr_get hrs lr;;
  RET (addr, lsv).

Lemma hrs_abarg_spec hrs aba
  :WHEN hrs_abarg hrs aba ~> r THEN
  forall ctx (sis: sistate)
  (RR: ris_refines_ok ctx hrs sis),
  exists lr,
    sexec_abarg sis aba = Some (fst r, lr) /\
    list_sval_equiv ctx (snd r) lr /\
    alive (eval_list_sval ctx (snd r)).
Proof.
  generalize hrs_lr_get_spec_alive; intros GET.
  unfold hrs_abarg, sexec_abarg; autodestruct; wlp_simplify.
  intros; feapply GET; try_simplify_someHyps.
Qed.

Global Opaque hrs_abarg.
Local Hint Resolve hrs_abarg_spec: wlp.

(* Auxiliary functions for testing the membership / inclusion of okclause *)

Section OKset_IMP.

Program Definition okclause_eq_test (c0 c1 : okclause):
  ??{ forall ctx, eval_okclause ctx c0 <-> eval_okclause ctx c1 }+{True} :=
  DO b <~ mk_annot (okclause_hash_eq c0 c1);;
  if dec b then RET (left _) else RET (right _).
Next Obligation.
  rewrite <-!eval_okclauseb_iff.
  try (eapply okclause_hash_eq_correct, okclause_set_hid_correct in H as ->);
  try (eapply okclause_hash_eq_correct, okclause_set_hid_correct in H0 as ->);
  reflexivity.
Qed.

Program Fixpoint exists_forall_imp [A : Type] [P Q : A -> Prop] (t : forall (x : A), ??{P x }+{Q x}) (l : list A)
  : ??{Exists P l}+{Forall Q l} :=
  match l with
  | nil     => RET (right _)
  | x :: xs =>
      DO b0 <~ t x;;
      if b0 then RET (left _)
      else DO b1 <~ exists_forall_imp t xs;;
           RET (if b1 then left _ else right _)
  end.

Local Transparent OKset.pred.

Program Definition okclause_in (c : okclause) (cs : OKset.t)
  : ??{ forall ctx, OKset.eval ctx cs -> eval_okclause ctx c }+{True} :=
  DO b <~ exists_forall_imp (okclause_eq_test c) cs;;
  RET (if b then left _ else right _).
Next Obligation.
  match goal with m : Exists _ _ |- _ => rename m into EX end.
  (* For compatibility with various versions: find hypotheses regardless of name *)
  apply Exists_exists in EX as (? & HIN & HEQ); subst.
  match goal with m : OKset.eval ctx cs |- _ => rename m into EVAL end.
  eapply Forall_forall in EVAL.
  2:exact HIN.
  rewrite HEQ; auto.
Qed.

Program Definition okset_incl (cs0 cs1 : OKset.t)
  : ??{ forall ctx, OKset.eval ctx cs1 -> OKset.eval ctx cs0 }+{True} :=
  DO b <~ exists_forall_imp (fun c =>
    DO b <~ okclause_in c cs1;;
    RET (Sumbool.sumbool_not _ _ b)) cs0;;
  RET (if b then right _ else left _).
Next Obligation.
  eapply Forall_impl.
  2: eassumption.
  intros ? H_IN. apply H_IN. auto.
Qed.

Definition assert_okset_incl (cs0 cs1 : OKset.t) : ?? unit :=
  Sets.assert_list_incl mk_okclause_hash_params cs0 cs1.

Lemma assert_okset_incl_correct cs0 cs1:
  WHEN assert_okset_incl cs0 cs1 ~> _ THEN
  forall ctx, OKset.eval ctx cs1 -> OKset.eval ctx cs0.
Proof.
  wlp_simplify.
  eapply incl_Forall; eauto.
Qed.
Global Opaque assert_okset_incl.

End OKset_IMP.

(* Adding an OKset as an hyp/pre *)

Section Add_OKset.

(* Add a predicate [cs] to a precondition [pre].
   If [hy] can be false if this operation is used to implement a [add_pre] on the sistate
   ([hrs_add_okset_pre_correct]), otherwise it must be set ([hrs_add_okset_rhy_correct]).
   This second case is used to add the hypotheses assumed by the rewriting rules. *)
Definition hrs_okset_union (m : se_mode) (hy : bool) (pre cs : OKset.t) : ?? OKset.t :=
  if se_ok_check m || (hy && se_ok_equiv m) then (
    DO bin <~ okset_incl cs pre;; (** TODO: Improve efficiency of this test ! *)
    if bin then RET pre
    else FAILWITH "hrs_rsv_set: adding potential failure"
  ) else
    RET (OKset.union cs pre).

Lemma hrs_okset_union_correct ctx m hy pre cs:
  WHEN hrs_okset_union m hy pre cs ~> s THEN
  OKset.eval ctx s <-> OKset.eval ctx pre /\ OKset.eval ctx cs.
Proof.
  unfold hrs_okset_union; autodestruct; intros _.
  - wlp_seq; intros [INCL|_] _; wlp_simplify.
  - wlp_seq. rewrite OKset.eval_union. tauto.
Qed.

Lemma hrs_okset_union_check ctx m hy pre cs
  (CH: se_ok_check m || (hy && se_ok_equiv m) = true):
  WHEN hrs_okset_union m hy pre cs ~> s THEN
  OKset.eval ctx s <-> OKset.eval ctx pre.
Proof.
  unfold hrs_okset_union; rewrite CH; simpl; wlp_simplify.
Qed.

Global Opaque hrs_okset_union.

Definition hrs_add_okset (m : se_mode) (hy : bool) (hrs : ristate) (cs : OKset.t) : ?? ristate :=
  DO cs' <~ hrs_okset_union m hy (ris_pre hrs) cs;;
  RET (ris_pre_set hrs cs').

Lemma hrs_add_okset_impl ctx m hy hrs cs:
  WHEN hrs_add_okset m hy hrs cs ~> hrs1 THEN
  ris_ok ctx hrs1 -> OKset.eval ctx cs.
Proof.
  unfold hrs_add_okset; wlp_seq.
  intros cs' CS; apply hrs_okset_union_correct with (ctx:=ctx) in CS.
  unfold ris_ok; simpl; tauto.
Qed.

Lemma hrs_add_okset_rhy_correct m ctx hrs sis cs
  (RR : ris_refines_ok ctx hrs sis):
  WHEN hrs_add_okset m true hrs cs ~> hrs1 THEN
  ris_refines m ctx hrs1 sis.
Proof.
  unfold hrs_add_okset; wlp_seq.
  intros cs' CS; apply hrs_okset_union_correct with (ctx:=ctx) in CS as U.
  destruct RR.
  apply ris_refines_intro.
  - case se_ok_equiv eqn:SRC.
    + constructor; auto.
      split; intros _; auto.
      unfold ris_ok; simpl.
      eapply hrs_okset_union_check in CS as ->; auto.
      rewrite SRC; apply orb_true_r.
    + constructor; tauto.
  - constructor; tauto.
Qed.

Lemma hrs_add_okset_pre_correct m ctx hrs sis cs (pre : okpred)
  (RR  : ris_refines_ok ctx hrs sis)
  (EQV : OKset.eval ctx cs <-> `pre ctx):
  WHEN hrs_add_okset m false hrs cs ~> hrs1 THEN
  ris_refines m ctx hrs1 (add_pre pre sis).
Proof.
  unfold hrs_add_okset; wlp_seq.
  intros cs' CS; apply hrs_okset_union_correct with (ctx:=ctx) in CS.
  destruct RR. apply ris_refines_intro.
    2:{ constructor; simpl; assumption. }
  apply ok_equivp_intro_eqv; auto.
  rewrite ok_add_pre, <-EQV.
  unfold ris_ok; simpl; tauto.
Qed.

Lemma hrs_add_okset_rel m rcs hrs cs:
  WHEN hrs_add_okset m rcs hrs cs ~> hrs' THEN
  ris_rel m hrs hrs'.
Proof.
  unfold hrs_add_okset; wlp_seq; intros ? H; constructor; simpl; auto.
  - intros ? OK_RPRE; eapply hrs_okset_union_correct in H; apply H in OK_RPRE;
    tauto.
  - intros C ? OK_RPRE; eapply hrs_okset_union_check in H.
    + apply H in OK_RPRE; tauto.
    + rewrite C. reflexivity.
Qed.
Global Opaque hrs_add_okset.

End Add_OKset.

(** Stores *)

Section Stores.

Definition store_okset chk addr args sinfo
  : ?? OKset.t :=
  DO ok0 <~ hOKvalidAccess Memtype.Writable chk addr args;;
  DO ok1 <~ match store_aaddr sinfo with
            | Some av =>
                DO ok <~ hOKaddrMatch addr args av;;
                RET (OKset.singleton (`ok))
            | None =>
                RET OKset.empty
            end;;
  RET (OKset.union (OKset.singleton (`ok0)) ok1).

Lemma store_okset_correct ctx m chk addr args sinfo src
  (MALIVE : alive (eval_smem ctx m))
  (SALIVE : alive (eval_sval ctx src)):
  WHEN store_okset chk addr args sinfo ~> ok THEN
  OKset.eval ctx ok <-> alive (eval_smem ctx (fSstore m chk addr args sinfo src)).
Proof.
  unfold store_okset; wlp_seq.
  intros [ok0 OK0] _ ok1 OK1.
  rewrite OKset.eval_union, OKset.eval_singleton; simpl.
  rewrite (okclause_eqP OK0).
  simpl.
  destruct eval_list_sval           eqn:EARGS; simpl. 2:split; solve [congruence|tauto].
  destruct eval_addressing as [va|] eqn:EADDR; simpl. 2:split; solve [congruence|tauto].
  assert (OKset.eval ctx ok1 <-> if_Some (store_aaddr sinfo) (ValueDomain.vmatch (cbc ctx) va)) as ->. {
    revert ok1 OK1; refine (revert_wlp_0 _).
    autodestruct; intro; wlp_seq; simpl.
    - intros [ok1 OK1] _; simpl.
      rewrite OKset.eval_singleton, (okclause_eqP OK1); simpl.
      rewrite EARGS; simpl; unfold BTL.adp_addr_match.
      rewrite EADDR; reflexivity.
    - intuition eauto using OKset.eval_empty.
  }
  apply elim_alive in MALIVE as (vm   & EMEM); rewrite EMEM.
  apply elim_alive in SALIVE as (vsrc & ESRC); rewrite ESRC.
  unfold mem_valid_accessv, Memory.Mem.storev.
  destruct va; try (split; repeat autodestruct; solve [congruence|tauto]).
  erewrite mem_valid_access_preserv, <- store_success_iff with (v := vsrc) by eauto.
  autodestruct; intuition.
Qed.


Definition hrewrite_store (sm: smem)
  (chunk: memory_chunk) (addr: addressing) (lsv: list_sval) sinfo (sv : sval)
  : ?? smem :=
  match rewrite_store RRULES sm chunk addr lsv sinfo sv with
  | Some fsv => fsmem_proj fsv
  | None => hSstore sm chunk addr lsv sinfo sv
  end.

Lemma hrewrite_store_correct ctx sm chunk addr lsv aaddr sv:
  let sm1 := fSstore sm chunk addr lsv aaddr sv in
  forall (MALIVE : alive (eval_smem ctx sm1)),
  WHEN hrewrite_store sm chunk addr lsv aaddr sv ~> rew THEN
  smem_equiv ctx rew sm1.
Proof.
  do 2 intro; unfold hrewrite_store.
  case rewrite_store as [rew|] eqn:REW0; intros rew' REW.
  + apply fsmem_proj_correct in REW. rewrite <- REW.
    eapply rewrite_store_correct in REW0; eauto.
  + apply hSstore_correct in REW; eauto.
Qed.
Global Opaque hrewrite_store.

Definition hrs_set_store mode chk addr args src sinfo (hrs : ristate): ?? ristate :=
  DO oks <~ store_okset chk addr args sinfo;;
  DO hm  <~ hrewrite_store (ris_smem hrs) chk addr args sinfo src;;
  DO h1  <~ hrs_add_okset mode false hrs oks;;
  RET (rset_smem hm h1).

Lemma hrs_set_store_spec ctx sis mode chk addr args src sinfo hrs
  (RR : ris_refines_ok ctx hrs sis)
  (AALIVE : alive (eval_list_sval ctx args))
  (VALIVE : alive (eval_sval ctx src)):
  WHEN hrs_set_store mode chk addr args src sinfo hrs ~> hrs' THEN
  let m1 := fSstore (ris_smem hrs) chk addr args sinfo src in
  ris_refines mode ctx hrs' (set_smem m1 sis).
Proof.
  unfold hrs_set_store.
  wlp_seq; intros oks OKS hm REW h1 PRE; intros.
  eapply hrs_add_okset_pre_correct in PRE; eauto.
    2:{ simpl; unfold OKset.eval; reflexivity. }
  eapply store_okset_correct in OKS; eauto.
  unfold OKset.eval in OKS.
  apply ris_refines_intro.
  - simpl. eapply ok_equivp_morph. apply PRE. all:try reflexivity.
    rewrite ok_add_pre, ok_set_smem, OKS.
    reflexivity.
  - intros ROK SOK.
    apply ok_ref in PRE. 2:apply ROK.
    constructor; try apply PRE.
    eapply hrewrite_store_correct in REW; eauto.
    apply SOK.
  - erewrite MEM_EQ; eauto.
    eapply OK_SMEM, SOK; eauto.
Qed.

Lemma hrs_set_store_rel mode chk addr args src sinfo hrs:
  WHEN hrs_set_store mode chk addr args src sinfo hrs ~> rst THEN
  ris_rel mode hrs rst.
Proof.
  unfold hrs_set_store; wlp_seq; intros.
  erewrite hrs_add_okset_rel by eauto.
  constructor; auto.
Qed.
Global Opaque hrs_set_store.

End Stores.

(** Memcpy *)

Section Memcpy.

Definition mcpy_ok (mc: memcpy_args list_sval): ?? OKset.t :=
  DO ok0 <~ hOKvalidMemcpy (mcpy_chk mc) (mcpy_daddr mc) (mcpy_dargs mc) (mcpy_saddr mc) (mcpy_sargs mc) (mcpy_info mc);;
  RET (OKset.singleton (`ok0)).

Local Opaque memcpy_run adp_memcpy adp_memcpy_dec.

Lemma memcpy_run_preserv_alive m ctx chk args sm: eval_smem ctx sm = Some m ->
    alive (memcpy_run chk args (cm1 ctx)) <-> alive (memcpy_run chk args m).
Proof.
   intros; apply memcpy_perm_preserv_valid_equiv.
   intros; eapply mem_perm_preserv; eauto.
   unfold Memory.Mem.block_align; erewrite mem_align_preserv; eauto.
Qed.

Lemma mcpy_ok_correct sm ctx mc:
  WHEN mcpy_ok mc ~> ok THEN
  (alive (eval_smem ctx sm) /\ OKset.eval ctx ok) <-> alive (eval_smem ctx (fmcpy mc sm)).
Proof.
  unfold mcpy_ok; wlp_seq.
  intros [ok0 OK0]. rewrite OKset.eval_singleton, (okclause_eqP OK0); cbn.
  intros _; split;
  (repeat (autodestruct; cbn; try (intuition congruence));
  intros; unfold Memory.Mem.block_align in *; erewrite mem_align_preserv in *; eauto;
  erewrite (memcpy_run_preserv_alive m) in *; intuition congruence || eauto).
Qed.

Definition hmcpy (mc: memcpy_args list_sval) sm: ?? smem :=
 match rewrite_memcpy RRULES mc sm with
  | Some fsv =>
     print "@";; (* TODO: remove me ! *)
     fsmem_proj fsv
  | None =>
     print "!";; (* TODO: remove me ! *)
     hSmemcpy sm (mcpy_chk mc) (mcpy_daddr mc) (mcpy_dargs mc) (mcpy_saddr mc) (mcpy_sargs mc) sm (mcpy_info mc)
  end.

Local Opaque eval_smem.

Lemma hmcpy_correct ctx sm mc:
  WHEN hmcpy mc sm ~> sm' THEN 
  let sm1 := fmcpy mc sm in alive (eval_smem ctx sm1) -> smem_equiv ctx sm' sm1.
Proof.
  unfold hmcpy. repeat autodestruct; wlp_simplify.
  symmetry; etransitivity. 2: eauto.
  erewrite <- rewrite_memcpy_correct; eauto.
Qed.

(** merge support for memcpy (only for target executions) *)

Definition mcpy_sval (mc: memcpy_args (list reg)) hrs: ?? memcpy_args list_sval :=
  DO dlsv <~ hrs_lr_get hrs (mcpy_dargs mc);;
  DO slsv <~ hrs_lr_get hrs (mcpy_sargs mc);;
  RET (mk_mcpy (mcpy_chk mc) (mcpy_daddr mc) dlsv (mcpy_saddr mc) slsv (mcpy_info mc)).

Fixpoint mcpy_merge_sval (seq: list (memcpy_args (list reg))) hrs acc: ?? list (memcpy_args list_sval) :=
  match seq with
  | nil => RET (List.rev_append acc nil)
  | mc0::seq0 => 
    DO mc1 <~ mcpy_sval mc0 hrs;;
    mcpy_merge_sval seq0 hrs (mc1::acc)
  end.

Fixpoint mcpy_merge_ok (seq: list (memcpy_args list_sval)) ok: ?? OKset.t :=
  match seq with
  | nil => RET ok
  | mc0::seq0 => 
    DO ok1 <~ mcpy_ok mc0;;
    mcpy_merge_ok seq0 (OKset.union ok1 ok) 
  end.

Lemma mcpy_merge_ok_spec ctx seq: forall sm ok,
  WHEN mcpy_merge_ok seq ok ~> ok' THEN 
   (OKset.eval ctx ok <-> alive (eval_smem ctx sm)) -> (OKset.eval ctx ok' <-> alive (eval_smem ctx (fmcpy_merge seq sm))).
Proof.
  induction seq.
  + wlp_simplify.
  + cbn; intros; wlp_seq.
    intros ok0 OK0. eapply (mcpy_ok_correct sm ctx) in OK0.
    eapply wlp_monotone. eapply (IHseq (fmcpy a sm)).
    cbn. intros ok1 _. rewrite OKset.eval_union, <- OK0.
    intros H H0. apply H. rewrite H0. clear IHseq H H0 OK0. intuition.
Qed.

Lemma mcpy_merge_ok_correct ctx sm seq
  (MALIVE : alive (eval_smem ctx sm)):
   WHEN mcpy_merge_ok seq OKset.empty ~> ok THEN 
    OKset.eval ctx ok <-> alive (eval_smem ctx (fmcpy_merge seq sm)).
Proof.
  intros; eapply wlp_monotone. eapply mcpy_merge_ok_spec.
  cbn. intros ok _ ->. reflexivity.
  split; auto.
  intros; apply OKset.eval_empty. 
Qed.

Fixpoint hmcpy_merge (seq: list (memcpy_args list_sval)) sm: ?? smem :=
  match seq with
  | nil => RET sm
  | mc0::seq0 => DO sm' <~ hmcpy mc0 sm;; hmcpy_merge seq0 sm'
  end.

Lemma hmcpy_merge_correct ctx seq: forall sm,
  WHEN hmcpy_merge seq sm ~> sm' THEN let sm1 := fmcpy_merge seq sm in alive (eval_smem ctx sm1) -> smem_equiv ctx sm' sm1.
Proof.
  induction seq as [|mc seq].
  + wlp_simplify.
  + cbn; intros; wlp_seq.
    intros sm0 SM0. 
    eapply wlp_monotone. eapply IHseq.
    cbn. intros sm1 _.
    intros H1 H2.
    assert (X: alive (eval_smem ctx (fmcpy mc sm))). {
      intros X. apply H2. apply fmcpy_merge_alive_monotonic. auto.
    }
    eapply hmcpy_correct in SM0; eauto.
    lapply SM0; eauto.
    clear SM0; intros SM0.
    eapply fmcpy_merge_morph_smem_equiv in SM0.
    rewrite !SM0 in H1. auto.
Qed.

Definition hmerge_memcpy mode chk da dv sa sv (iinfo: inst_info) (hrs : ristate): ?? (OKset.t * smem) :=
  let sm := ris_smem hrs in
  let tmc := mk_mcpy chk da dv sa sv iinfo in
  match memcpy_merge iinfo with
  | nil => (* not a merge *)
     DO ok <~ mcpy_ok tmc;;
     DO sm' <~ hmcpy tmc sm;;
     RET (ok, sm')
  | seq => 
     (* we try to validate a memcpy merge: this requires to be on the target block! *)
     assert_b (negb mode)
              "unsupported memcpy merge/split on source block";;
     DO seq <~ mcpy_merge_sval seq hrs nil;;
     assert_b (check_memcpy_merge seq tmc (memcpy_balp iinfo))
              "validation of memcpy merge failed";;
     DO ok <~ mcpy_merge_ok seq OKset.empty;;
     DO sm' <~ hmcpy_merge seq sm;;
     RET (ok, sm')
  end.

Lemma hmerge_memcpy_correct mode ctx chk da dv sa sv info hrs sis
  (RR : ris_refines_ok ctx hrs sis)
  (DALIVE : alive (eval_list_sval ctx dv))
  (SALIVE : alive (eval_list_sval ctx sv)):
  WHEN hmerge_memcpy mode chk da dv sa sv info hrs ~> r THEN
    let sm := ris_smem hrs in
    let sm1 := fSmemcpy sm chk da dv sa sv sm info in
       (ok_equivp True (alive (eval_smem ctx sm1)) (OKset.eval ctx (fst r)) mode)
    /\ ((OKset.eval ctx (fst r)) -> smem_equiv ctx (snd r) sm1).
Proof.
  unfold hmerge_memcpy.
  set (sm := ris_smem hrs).
  replace (fSmemcpy sm chk da dv sa sv sm info) with (fmcpy (mk_mcpy chk da dv sa sv info) sm) by auto.
  assert (MALIVE: alive (eval_smem ctx sm)). {
    unfold sm; erewrite MEM_EQ; eauto.
    eapply OK_SMEM, SOK; eauto.
  }
  destruct memcpy_merge.
  * wlp_seq; intros ok OKS rew REW; intros; cbn.
    eapply mcpy_ok_correct in OKS.
    split.
    + intros; eapply ok_equivp_intro_eqv; eauto.
      intuition eauto.
    + intros; eapply hmcpy_correct; eauto.
      tauto.
  * wlp_seq. destruct mode; cbn; try congruence.
    intros _ _ seq SEQ VALID _ ok OKS rew REW; intros; cbn.
    eapply mcpy_merge_ok_correct in OKS; eauto.
    eapply hmcpy_merge_correct in REW; eauto. cbn in *.
    specialize (check_memcpy_merge_correct ctx _ _ _ VALID).
    clear VALID; unfold fmcpy; cbn; intros VALID. 
    split.
    + econstructor.
      intros ALIVE. rewrite OKS in ALIVE.
      erewrite VALID; eauto.
    + intros ALIVE. rewrite OKS in ALIVE.
      erewrite VALID; eauto.
Qed.

(** entry-point for memcpy execution *)

Definition hrs_set_memcpy mode chk da dv sa sv iinfo (hrs : ristate): ?? ristate :=
  DO r <~ hmerge_memcpy (se_ok_equiv mode) chk da dv sa sv iinfo hrs;;
  DO h1  <~ hrs_add_okset mode false hrs (fst r);;
  RET (rset_smem (snd r) h1).

Lemma hrs_set_memcpy_spec ctx sis mode chk da dv sa sv iinfo hrs
  (RR : ris_refines_ok ctx hrs sis)
  (DALIVE : alive (eval_list_sval ctx dv))
  (SALIVE : alive (eval_list_sval ctx sv)):
  WHEN hrs_set_memcpy mode chk da dv sa sv iinfo hrs ~> hrs' THEN
  let sm1 := fSmemcpy (ris_smem hrs) chk da dv sa sv (ris_smem hrs) iinfo in
  ris_refines mode ctx hrs' (set_smem sm1 sis).
Proof.
  unfold hrs_set_memcpy.
  wlp_seq; intros rew REW h1 PRE; intros.
  eapply hrs_add_okset_pre_correct in PRE; eauto.
    2:{ simpl; unfold OKset.eval; reflexivity. }
  eapply hmerge_memcpy_correct in REW; eauto.
  destruct REW as (OKS & REW).
  unfold OKset.eval in OKS. cbn in *.
  apply ris_refines_intro.
  - cbn.
    generalize PRE; apply OK_EQUIV in PRE.
    inv PRE; inv OKS; try congruence.
    + econstructor.
      intros; lapply IMP; auto. cbn.
      rewrite ok_add_pre, ok_set_smem.
      tauto.
    + econstructor; auto.
      rewrite EQV. rewrite ok_add_pre, ok_set_smem.
      tauto.
  - intros ROK SOK0.
    apply ok_ref in PRE. 2:apply ROK.
    constructor; try apply PRE.
    cbn in *. apply REW.
    apply PRE.
Qed.

Lemma hrs_set_memcpy_rel mode chk da dv sa sv iinfo hrs:
  WHEN hrs_set_memcpy mode chk da dv sa sv iinfo hrs ~> rst THEN
  ris_rel mode hrs rst.
Proof.
  unfold hrs_set_memcpy; wlp_seq; intros.
  erewrite hrs_add_okset_rel by eauto.
  constructor; auto.
Qed.

Global Opaque hrs_set_memcpy.
Local Transparent eval_smem.


End Memcpy.



(** ** Assignment of registers *)

Section Rewriting.

Definition hrewrite_load (sm: smem)
  (trap : trapping_mode) (chunk: memory_chunk) (addr: addressing) (lsv: list_sval) aaddr
  : ?? sval :=
  match rewrite_load RRULES sm trap chunk addr lsv aaddr with
  | Some fsv => fsval_proj fsv
  | None =>
      DO load <~ hSload sm trap chunk addr lsv;;
      match aaddr with
      | Some aaddr =>
          DO okc <~ hOKaddrMatch addr lsv aaddr;;
          hSmayUndef (`okc) load
      | None =>
          RET load
      end
  end.

Lemma hrewrite_load_correct sm trap chunk addr lsv aaddr:
  WHEN hrewrite_load sm trap chunk addr lsv aaddr ~> rew THEN
  forall ctx,
  alive (eval_smem ctx sm) ->
  sval_equiv ctx rew (root_apply (Rload trap chunk addr aaddr) lsv sm).
Proof.
  unfold hrewrite_load, proj1_sig.
  case rewrite_load as [rew|] eqn:REW.
  - intros rew1 PROJ; intros.
    apply fsval_proj_correct in PROJ as <-.
    eapply rewrite_load_correct in REW; eauto.
  - wlp_seq; intros load LOAD. eapply hSload_correct in LOAD.
    unfold root_apply; case aaddr as [|]; try wlp_seq.
    + intros [okc OKC] _ rew MU; intros.
      eapply hSmayUndef_correct in MU as ->; try reflexivity; eauto.
    + intros.
      apply LOAD; reflexivity.
Qed.
Global Opaque hrewrite_load.


Definition fst_lhsv_imp lhsv :=
  match lhsv with
  | Scons sv (Snil _) _ => RET sv
  | _ => FAILWITH "fst_lhsv_imp: move args bug - should never occur"
  end.

Lemma fst_lhsv_imp_correct (lhsv: list_sval): forall ctx v,
  WHEN fst_lhsv_imp lhsv ~> sv THEN forall
  (HEVAL: eval_list_sval ctx lhsv = Some [v]),
  eval_sval ctx sv = Some v.
Proof.
  unfold fst_lhsv_imp; case lhsv as [|? [|]]; wlp_simplify.
  revert HEVAL; autodestruct.
Qed.
Global Opaque fst_lhsv_imp.

(** Simplify a symbolic value before assignment to a register *)

(* When true, the move operations are directly removed by [simplify] before [rewrite_ops]. *)
Definition try_simplify_move (iinfo : option BTL.inst_info) : bool :=
  match RRULES with
  | RRpromotion => false (* RRromotion needs to rewrite some moves into casts. *)
  | _ => true
  end.

Definition simplify (rsv: root_op) (lhsv: list_sval) (iinfo : option BTL.inst_info) (sm: smem)
  : ?? sval * OKset.t  :=
  match rsv with
  | Rop op =>
      let lsv := list_of_lsv lhsv in
      match (ASSERT (try_simplify_move iinfo) IN is_move_operation op lsv) with
      | Some arg =>
          DO sv <~ fst_lhsv_imp lhsv;;
          RET (sv, OKset.empty)
      | None =>
        match rewrite_ops RRULES op lsv iinfo with
        | Some (fsv, pre) =>
            DO sv   <~ fsval_proj fsv;;
            DO pre' <~ imp_map fokclause_proj pre;;
            RET (sv, OKset.of_list pre')
        | None =>
            DO sv <~ hSop op lhsv;;
            RET (sv, OKset.empty)
        end
      end
  | Rload _ chunk addr aaddr =>
      (* We represent all loads using non-trapping loads. *)
      DO sv <~ hrewrite_load sm NOTRAP chunk addr lhsv aaddr;;
      RET (sv, OKset.empty)
  end.

Lemma load_alive_eq_NOTRAP ctx trap chk addr aa args sm:
  let sv0 := root_apply (Rload trap   chk addr aa) args sm in
  let sv1 := root_apply (Rload NOTRAP chk addr aa) args sm in
  alive (eval_sval ctx sv0) ->
  sval_equiv ctx sv0 sv1.
Proof.
  case trap; try reflexivity; simpl; repeat (simpl; autodestruct).
Qed.

Lemma simplify_spec ctx rsv lhsv iinfo sm:
  let sv0 := root_apply rsv lhsv sm in
  WHEN simplify rsv lhsv iinfo sm ~> res THEN
  let (sv1, pre) := res in
  forall
  (* The simplification only has to be correct if the original expression evaluates without error
     and if the precondition returned is satisfied. *)
  (SEVAL: eval_sval ctx sv0 <> None)
  (PRE:   OKset.eval ctx pre),
  sval_equiv ctx sv0 sv1.
Proof.
  intros sv0.
  destruct rsv as [op|trap chunk addr]; unfold simplify.
  - set (lsv := list_of_lsv lhsv).
    destruct (ASSERT (try_simplify_move iinfo) IN is_move_operation op lsv) eqn:HMOVE.
    + revert HMOVE; autodestruct; intros _ ?.
      wlp_seq; intros sv1 MV; subst sv0; simpl.
      apply is_move_operation_correct in HMOVE as [-> ->]; simpl.
      repeat autodestruct. intros _ _ SEVAL _ _.
      eapply fst_lhsv_imp_correct in MV as ->; auto.
    + case rewrite_ops as [(rew, pre)|] eqn:REW; wlp_seq.
      * intros sv1 PJ0 pre' PJ1.
        apply fsval_proj_correct in PJ0 as <-.
        rewrite OKset.eval_of_list.
        eapply okclause_proj_list_correct in PJ1 as <-.
        simpl. autodestruct. intros.
        eapply rewrite_ops_correct in REW. rewrite <-REW. reflexivity.
        -- erewrite lmap_sv_eq, map_opt_tot, map_id; reflexivity.
        -- reflexivity.
        -- rewrite <- EQ, !eval_list_sval_eq, l_lsv_l. reflexivity.
        -- assumption.
      * intros sv1 H _. eapply hSop_correct in H as ->; reflexivity.
  - wlp_seq.
    intros sv1 REW SEVAL _; unfold sv0.
    apply load_alive_eq_NOTRAP in SEVAL as EQ_NT. rewrite EQ_NT.
    apply hrewrite_load_correct in REW as ->; eauto.
    revert SEVAL; unfold sv0; repeat (simpl; autodestruct).
Qed.
Global Opaque simplify.

End Rewriting.

(* Returns an OKset representing the fact that [rsv] evaluates without error. *)
Definition hrs_rsv_eval_okset (m : se_mode) (rsv : root_op) (args : list_sval) (emem : smem)
  : ?? list okclause :=
  match rsv with
  | Rop op =>
      if is_trapping_op op || negb (Nat.eqb (lsv_length args) (args_of_operation op))
      then DO sv  <~ hSop op args;;
           DO okc <~ hOKalive sv;;
           RET (OKset.singleton (`okc))
      else RET OKset.empty
  | Rload TRAP chk addr _ =>
      DO okc <~ hOKvalidAccess Memtype.Readable chk addr args;;
      RET (OKset.singleton (`okc))
  | Rload NOTRAP _ _ _ =>
      RET OKset.empty
  end.

Lemma fSmayUndef_opt_alive_iff ctx okc sv:
  alive (eval_sval ctx (fSmayUndef_opt okc sv)) <-> alive (eval_sval ctx sv).
Proof.
  destruct okc; simpl; try autodestruct; try reflexivity.
  split; congruence.
Qed.

Lemma hrs_rsv_eval_okset_correct ctx m rsv args emem
  (EMEM:  alive (eval_smem ctx emem))
  (EARGS: alive (eval_list_sval ctx args)):
  WHEN hrs_rsv_eval_okset m rsv args emem ~> cs THEN
  alive (eval_sval ctx (root_apply rsv args emem)) <-> OKset.eval ctx cs.
Proof.
  apply elim_alive in EMEM as [? EMEM], EARGS as [? EARGS].
  unfold hrs_rsv_eval_okset, proj1_sig.
  repeat autodestruct; intros; wlp_seq.
  - intros sv ROP [okc OKC] _.
    rewrite OKset.eval_singleton.
    eapply okclause_eqP in OKC as ->.
    cbn - [eval_sval].
    eapply hSop_fSop_correct in ROP as ->.
    reflexivity.
  - apply orb_false_iff in EQ as (NTRAP & LEN).
    apply negb_false_iff, Nat.eqb_eq in LEN.
    split; intros _; auto using OKset.eval_empty.
    simpl; rewrite EARGS.
    apply is_trapping_op_sound; eauto.
    apply eval_list_sval_length in EARGS; congruence.
  - intros [okc OKC] _.
    rewrite OKset.eval_singleton; simpl.
    eapply okclause_eqP in OKC as ->.
    rewrite fSmayUndef_opt_alive_iff; simpl.
    rewrite EMEM, EARGS; simpl.
    destruct eval_addressing; simpl. 2:split;[congruence|tauto].
    unfold Memory.Mem.loadv, mem_valid_accessv;
    autodestruct; intro; try solve [split; congruence; tauto].
    etransitivity. apply load_success_iff.
    rewrite mem_valid_access_preserv by eauto.
    reflexivity.
  - split; intros _; auto using OKset.eval_empty.
    apply fSmayUndef_opt_alive_iff; simpl.
    rewrite EARGS, EMEM; repeat autodestruct.
Qed.

Global Opaque hrs_rsv_eval_okset.

(* Assign the result of [root_apply rsv lsv emem] to [r]. *)
Definition hrs_rsv_set (m : se_mode) r (rsv : root_op) (lsv : list_sval) (iinfo : option BTL.inst_info)
                       (emem : smem) (hrs : ristate)
  : ?? ristate :=
  DO ecs  <~ hrs_rsv_eval_okset m rsv lsv emem;;
  DO ok1  <~ hrs_okset_union m false (ris_pre hrs) ecs;;
  DO simp <~ simplify rsv lsv iinfo emem;;
  let (simp_sv, simp_hy) := simp in
  DO ok2  <~ hrs_okset_union m true ok1 simp_hy;;
  RET (ris_sreg_pre_set hrs (red_PTree_set r simp_sv hrs) ok2).

Lemma ris_set_reg_refines m ctx hrs sis r sv0 sv1 rok
  (RR:    ris_refines_ok ctx hrs sis)
  (EQV:   alive (eval_sval ctx sv1) -> Forall (eval_okclause ctx) rok -> sval_equiv ctx sv1 sv0)
  (OK_EQ: ok_equivp True (alive (eval_sval ctx sv1)) (OKset.eval ctx rok) m.(se_ok_equiv)):
  let hrs1 := ris_sreg_pre_set hrs (red_PTree_set r sv0 hrs) rok in
  let sis1 := set_sreg r sv1 sis in
  ris_refines m ctx hrs1 sis1.
Proof.
  apply ris_refines_intro; [|intros ROK SOK; constructor].
  - destruct RR.
    apply (ok_equivp_morph OK_EQ).
    + tauto.
    + rewrite ok_set_sreg. tauto.
    + reflexivity.
  - apply RR.
  - intro r0; rewrite ris_sreg_set_access, red_PTree_set_spec.
    simpl; unfold fset.
    case Pos.eq_dec, Reg.eq; subst; try congruence.
    + constructor; symmetry; apply EQV.
      * apply ok_set_sreg in SOK as [_ OK]; exact OK.
      * apply ROK.
    + apply RR.
Qed.

Lemma hrs_rsv_set_spec m ctx sis r rop args iinfo emem hrs
  (RR: ris_refines_ok ctx hrs sis)
  (AARG : alive (eval_list_sval ctx args))
  (AMEM : alive (eval_smem ctx emem)):
  WHEN hrs_rsv_set m r rop args iinfo emem hrs ~> hrs' THEN
  ris_refines m ctx hrs' (set_sreg r (root_apply rop args emem) sis).
Proof.
  unfold hrs_rsv_set.
  wlp_seq; intros ecs ECS ok1 AOK1 (simp_sv, simp_hy) SMP.
  wlp_seq; intros ok2 AOK2.
  eapply hrs_rsv_eval_okset_correct in ECS; eauto.
  eapply hrs_okset_union_correct in AOK1; simpl in AOK1; erewrite <- ECS in AOK1.
  apply hrs_okset_union_correct with (ctx:=ctx) in AOK2 as AOK2_0; simpl in AOK2_0.
  rewrite AOK1 in AOK2_0.
  apply ris_set_reg_refines; auto.
  - intros.
    eapply simplify_spec in SMP as <-; eauto. tauto.
  - case se_ok_equiv eqn:SE_M; constructor; auto.
    + apply hrs_okset_union_check with (ctx:=ctx) in AOK2 as ->.
        2:{ rewrite SE_M. apply orb_true_r. }
      rewrite AOK1.
      apply ROK in RR; unfold ris_ok in RR; tauto.
    + tauto.
Qed.

Lemma hrs_rsv_set_rel m dest rop args iinfo emem hrs:
  WHEN hrs_rsv_set m dest rop args iinfo emem hrs ~> rst THEN
  ris_rel m hrs rst.
Proof.
  wlp_simplify; constructor; simpl; try reflexivity; [|intro SI]; intro ctx;
  intros ?; simpl in *; try assumption.
  - eapply hrs_okset_union_correct with (ctx:=ctx) in Hexta0, Hexta2. simpl in *; tauto.
  - eapply hrs_okset_union_check   with (ctx:=ctx) in Hexta0, Hexta2; simpl in *. tauto.
    all:rewrite SI; reflexivity.
Qed.
Global Opaque hrs_rsv_set.

End SymbolicCommon.
