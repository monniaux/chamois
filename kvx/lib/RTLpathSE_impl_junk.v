(** Implementation and refinement of the symbolic execution

* a JUNK VERSION WITHOUT ANY FORMAL PROOF !!!

 *)

Require Import Coqlib Maps Floats.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import RTL RTLpath.
Require Import Errors Duplicate.
Require Import RTLpathSE_theory.
Require Import Axioms.

Local Open Scope error_monad_scope.
Local Open Scope option_monad_scope.

Require Export Impure.ImpHCons.
Export Notations.
Import HConsing.

Local Open Scope impure.

Import ListNotations.
Local Open Scope list_scope.

(** * Refinement of symbolic values/symbolic memories with hash-consing data *)

Inductive hsval :=
  | HSinput (r: reg) (hid:hashcode)
  | HSop (op:operation) (hlsv: hlist_sval)  (hsm: hsmem) (hid:hashcode)
  | HSload (hsm: hsmem) (trap: trapping_mode) (chunk: memory_chunk) (addr:addressing) (hlsv:hlist_sval) (hid:hashcode)
with hlist_sval := 
  | HSnil (hid:hashcode)
  | HScons (hsv: hsval) (hlsv: hlist_sval) (hid:hashcode)
(* symbolic memory *)
with hsmem :=
  | HSinit (hid:hashcode)
  | HSstore (hsm: hsmem) (chunk:memory_chunk) (addr:addressing) (hlsv:hlist_sval) (srce: hsval) (hid:hashcode).

Scheme hsval_mut := Induction for hsval Sort Prop
with hlist_sval_mut := Induction for hlist_sval Sort Prop
with hsmem_mut := Induction for hsmem Sort Prop.

Definition hsval_get_hid (hsv: hsval): hashcode :=
  match hsv with
  | HSinput _ hid => hid
  | HSop _ _ _ hid => hid
  | HSload _ _ _ _ _ hid => hid
  end.

Definition hlist_sval_get_hid (hlsv: hlist_sval): hashcode :=
  match hlsv with
  | HSnil hid => hid
  | HScons _ _ hid => hid
  end.

Definition hsmem_get_hid (hsm: hsmem ): hashcode :=
  match hsm with
  | HSinit hid => hid
  | HSstore _ _ _ _ _ hid => hid
  end.

Definition hsval_set_hid (hsv: hsval) (hid: hashcode): hsval :=
  match hsv with
  | HSinput r _ => HSinput r hid
  | HSop o hlsv hsm _ => HSop o hlsv hsm hid
  | HSload hsm trap chunk addr hlsv _ => HSload hsm trap chunk addr hlsv hid
  end.

Definition hlist_sval_set_hid (hlsv: hlist_sval) (hid: hashcode): hlist_sval :=
  match hlsv with
  | HSnil _ => HSnil hid
  | HScons hsv hlsv _ => HScons hsv hlsv hid
  end.

Definition hsmem_get_sid (hsm: hsmem ) (hid: hashcode): hsmem :=
  match hsm with
  | HSinit _ => HSinit hid
  | HSstore hsm chunk addr hlsv srce _ => HSstore hsm chunk addr hlsv srce hid
  end.

(* Symbolic final value -- from hash-consed values
It does not seem useful to hash-consed these final values (because they are final).
*)
Inductive hsfval :=
  | HSnone
  | HScall (sig:signature) (svos: hsval + ident) (lsv:hlist_sval) (res:reg) (pc:node)
  | HStailcall (sig:signature) (svos: hsval + ident) (lsv:hlist_sval)
  | HSbuiltin (ef:external_function) (sargs: list (builtin_arg hsval)) (res: builtin_res reg) (pc:node)
  | HSjumptable (sv: hsval) (tbl: list node)
  | HSreturn (res:option hsval)
.

Section CanonBuilding.

Variable hC_hsval: hashinfo hsval -> ?? hsval.
(*Hypothesis hC_hsval_correct: TODO *)

Variable hC_hlist_sval: hashinfo hlist_sval -> ?? hlist_sval.
(*Hypothesis hC_hlist_sval_correct: TODO *)

Variable hC_hsmem: hashinfo hsmem -> ?? hsmem.
(*Hypothesis hC_hsval_correct: TODO *)

(* First, we wrap constructors for hashed values !*)

Definition hSinput_hcodes (r: reg) :=
   DO hc <~ hash 1;;
   DO hv <~ hash r;;
   RET [hc;hv].
Extraction Inline hSinput_hcodes.

Definition hSinput (r:reg): ?? hsval :=
   DO hv <~ hSinput_hcodes r;;
   hC_hsval {| hdata:=HSinput r unknown_hid; hcodes :=hv; |}.


Definition hSop_hcodes (op:operation) (hlsv: hlist_sval)  (hsm: hsmem) :=
   DO hc <~ hash 2;;
   DO hv <~ hash op;;
   RET [hc;hv;hlist_sval_get_hid hlsv; hsmem_get_hid hsm].
Extraction Inline hSop_hcodes.

Definition hSop (op:operation) (hlsv: hlist_sval)  (hsm: hsmem): ?? hsval :=
   DO hv <~ hSop_hcodes op hlsv hsm;;
   hC_hsval {| hdata:=HSop op hlsv hsm unknown_hid; hcodes :=hv |}.


Definition hSload_hcodes (hsm: hsmem) (trap: trapping_mode) (chunk: memory_chunk) (addr:addressing) (hlsv:hlist_sval):=
   DO hc <~ hash 3;;
   DO hv1 <~ hash trap;;
   DO hv2 <~ hash chunk;;
   DO hv3 <~ hash addr;;
   RET [hc;hsmem_get_hid hsm;hv1;hv2;hv3;hlist_sval_get_hid hlsv].
Extraction Inline hSload_hcodes.

Definition hSload (hsm: hsmem) (trap: trapping_mode) (chunk: memory_chunk) (addr:addressing) (hlsv:hlist_sval): ?? hsval :=
   DO hv <~ hSload_hcodes hsm trap chunk addr hlsv;;
   hC_hsval {| hdata:=HSload hsm trap chunk addr hlsv unknown_hid; hcodes :=hv |}.


Definition hSnil (_: unit): ?? hlist_sval :=
   hC_hlist_sval {| hdata:=HSnil unknown_hid; hcodes := nil |}.

Definition hScons (hsv: hsval) (hlsv: hlist_sval): ?? hlist_sval :=
   hC_hlist_sval {| hdata:=HScons hsv hlsv unknown_hid; hcodes := [hsval_get_hid hsv; hlist_sval_get_hid hlsv] |}.

Definition hSinit (_: unit): ?? hsmem :=
   hC_hsmem {| hdata:=HSinit unknown_hid; hcodes := nil |}.

Definition hSstore_hcodes (hsm: hsmem) (chunk: memory_chunk) (addr:addressing) (hlsv:hlist_sval) (srce: hsval):=
   DO hv1 <~ hash chunk;;
   DO hv2 <~ hash addr;;
   RET [hsmem_get_hid hsm;hv1;hv2;hlist_sval_get_hid hlsv;hsval_get_hid srce].
Extraction Inline hSstore_hcodes.

Definition hSstore (hsm: hsmem) (chunk:memory_chunk) (addr:addressing) (hlsv:hlist_sval) (srce: hsval): ?? hsmem :=
   DO hv <~ hSstore_hcodes hsm chunk addr hlsv srce;;
   hC_hsmem {| hdata:=HSstore hsm chunk addr hlsv srce unknown_hid; hcodes := hv |}.


(** * Implementation of local symbolic internal states 
*)

(** name : Hash-consed Symbolic Internal state local. Later on we will use the
    refinement to introduce hash consing *)
Record hsistate_local := 
  { 
    (** [hsi_smem] represents the current smem symbolic evaluations.
        (we can recover the previous one from smem)  *)
    hsi_smem:> hsmem;
    (** For the values in registers:
        1) we store a list of sval evaluations
        2) we encode the symbolic regset by a PTree *)
    hsi_ok_lsval: list hsval;
    hsi_sreg:> PTree.t hsval
  }.

Definition hsi_sreg_get (hst: PTree.t hsval) r: ?? hsval :=
   match PTree.get r hst with 
   | None => hSinput r
   | Some sv => RET sv
   end.

Fixpoint hlist_args (hst: PTree.t hsval) (l: list reg): ?? hlist_sval :=
  match l with
  | nil => hSnil()
  | r::l =>
    DO v <~ hsi_sreg_get hst r;;
    DO hlsv <~ hlist_args hst l;;
    hScons v hlsv
  end.


(* Syntax and semantics of symbolic exit states *)
Record hsistate_exit := mk_hsistate_exit
  { hsi_cond: condition; hsi_scondargs: hlist_sval; hsi_elocal: hsistate_local; hsi_ifso: node }.


(** * Syntax and Semantics of symbolic internal state *)
Record hsistate := { hsi_pc: node; hsi_exits: list hsistate_exit; hsi_local: hsistate_local }.

(** ** Assignment of memory *)
Definition hslocal_store (hst:hsistate_local) chunk addr args src: ?? hsistate_local :=
   let pt := hst.(hsi_sreg) in
   DO hargs <~ hlist_args pt args;;
   DO hsrc <~ hsi_sreg_get pt src;;
   DO hm <~ hSstore hst chunk addr hargs hsrc;;
   RET {| hsi_smem := hm;
         hsi_ok_lsval := hsi_ok_lsval hst;
         hsi_sreg:= hsi_sreg hst
       |}.

(** ** Assignment of local state *)

Definition hsist_set_local (hst: hsistate) (pc: node) (hnxt: hsistate_local): hsistate :=
   {| hsi_pc := pc; hsi_exits := hst.(hsi_exits); hsi_local:= hnxt |}.

(** ** Assignment of registers *)

(* locally new symbolic values during symbolic execution *)
Inductive root_sval: Type :=
| Rop (op:operation)
| Rload (trap: trapping_mode) (chunk:memory_chunk) (addr:addressing)
.

Definition root_apply (rsv: root_sval) (lsv: list reg) (hst: hsistate_local) : ?? hsval :=
  DO hlsv <~ hlist_args hst lsv;;
  match rsv with
  | Rop op => hSop op hlsv hst
  | Rload trap chunk addr => hSload hst trap chunk addr hlsv
  end.

Local Open Scope lazy_bool_scope.

(* NB: return [false] if the rsv cannot fail *)
Definition may_trap (rsv: root_sval) (lsv: list reg): bool :=
  match rsv with 
  | Rop op => is_trapping_op op ||| negb (Nat.eqb (length lsv) (args_of_operation op))  (* cf. lemma is_trapping_op_sound *)
  | Rload TRAP _ _  => true
  | _ => false
  end.

(* simplify a symbolic value before assignment to a register *)
Definition simplify (rsv: root_sval) (lsv: list reg) (hst: hsistate_local): ?? hsval :=
  match rsv with
  | Rop op =>
     match is_move_operation op lsv with
     | Some arg => hsi_sreg_get hst arg (* optimization of Omove *)
     | None =>
       DO hsi <~ hSinit ();;
       DO hlsv <~ hlist_args hst lsv;;
       hSop op hlsv hsi (* magically remove the dependency on sm ! *)
     end
  | Rload _ chunk addr => 
       DO hlsv <~ hlist_args hst lsv;;
       hSload hst NOTRAP chunk addr hlsv
  end.

Definition red_PTree_set (r:reg) (sv: hsval) (hst: PTree.t hsval): PTree.t hsval :=
  match sv with
  | HSinput r' _ =>
     if Pos.eq_dec r r' 
     then PTree.remove r' hst
     else PTree.set r sv hst
  | _ => PTree.set r sv hst
  end.

Definition hslocal_set_sreg (hst:hsistate_local) (r:reg) (rsv:root_sval) lsv: ?? hsistate_local :=
  DO hsiok <~ 
   (if may_trap rsv lsv
    then DO hv <~ root_apply rsv lsv hst;; RET (hv::(hsi_ok_lsval hst))
    else RET (hsi_ok_lsval hst));;
  DO simp <~ simplify rsv lsv hst;;
  RET {| hsi_smem := hst;
         hsi_ok_lsval := hsiok;
         hsi_sreg := red_PTree_set r simp (hsi_sreg hst) |}.

(** ** Execution of one instruction *)

Definition hsiexec_inst (i: instruction) (hst: hsistate): ?? (option hsistate) := 
  match i with
  | Inop pc' => 
      RET (Some (hsist_set_local hst pc' hst.(hsi_local)))
  | Iop op args dst pc' =>
      DO next <~ hslocal_set_sreg hst.(hsi_local) dst (Rop op) args;;
      RET (Some (hsist_set_local hst pc' next))
  | Iload trap chunk addr args dst pc' =>
      DO next <~ hslocal_set_sreg hst.(hsi_local) dst (Rload trap chunk addr) args;;
      RET (Some (hsist_set_local hst pc' next))
  | Istore chunk addr args src pc' =>
      DO next <~ hslocal_store hst.(hsi_local) chunk addr args src;;
      RET (Some (hsist_set_local hst pc' next))
  | Icond cond args ifso ifnot _ =>
      let prev := hst.(hsi_local) in
      DO vargs <~ hlist_args prev args ;;
      let ex := {| hsi_cond:=cond; hsi_scondargs:=vargs; hsi_elocal := prev; hsi_ifso := ifso |} in
      RET (Some {| hsi_pc := ifnot; hsi_exits := ex::hst.(hsi_exits); hsi_local := prev |})
  | _ => RET None (* TODO jumptable ? *)
  end.

Definition some_or_fail {A} (o: option A) (msg: pstring): ?? A :=
  match o with
  | Some x => RET x
  | None => FAILWITH msg
  end.

Fixpoint hsiexec_path (path:nat) (f: function) (hst: hsistate): ?? hsistate :=
  match path with
  | O => RET hst
  | S p =>
    DO i <~ some_or_fail ((fn_code f)!(hst.(hsi_pc))) "hsiexec_path.internal_error.1";;
    DO ohst1 <~ hsiexec_inst i hst;;
    DO hst1 <~ some_or_fail ohst1 "hsiexec_path.internal_error.2";;
    hsiexec_path p f hst1
  end.

Record hsstate := { hinternal:> hsistate; hfinal: hsfval }.

Fixpoint hbuiltin_arg (hst: PTree.t hsval) (arg : builtin_arg reg): ?? builtin_arg hsval := 
  match arg with
  | BA r => 
         DO v <~ hsi_sreg_get hst r;;
         RET (BA v)
  | BA_int n => RET (BA_int (A:=hsval) n)
  | BA_long n => RET (BA_long (A:=hsval) n)
  | BA_float f0 => RET (BA_float (A:=hsval) f0)
  | BA_single s => RET (BA_single (A:=hsval) s)
  | BA_loadstack chunk ptr => RET (BA_loadstack (A:=hsval) chunk ptr)
  | BA_addrstack ptr => RET (BA_addrstack (A:=hsval) ptr)
  | BA_loadglobal chunk id ptr => RET (BA_loadglobal (A:=hsval) chunk id ptr)
  | BA_addrglobal id ptr => RET (BA_addrglobal (A:=hsval) id ptr)
  | BA_splitlong ba1 ba2 => 
    DO v1 <~ hbuiltin_arg hst ba1;;
    DO v2 <~ hbuiltin_arg hst ba2;;
    RET (BA_splitlong v1 v2)
  | BA_addptr ba1 ba2 => 
    DO v1 <~ hbuiltin_arg hst ba1;;
    DO v2 <~ hbuiltin_arg hst ba2;;
    RET (BA_addptr v1 v2)
  end.

Fixpoint hbuiltin_args (hst: PTree.t hsval) (args: list (builtin_arg reg)): ?? list (builtin_arg hsval) :=
  match args with
  | nil => RET nil
  | a::l =>
    DO ha <~ hbuiltin_arg hst a;;
    DO hl <~ hbuiltin_args hst l;;
    RET (ha::hl)
    end.

Definition hsum_left (hst: PTree.t hsval) (ros: reg + ident): ?? (hsval + ident) :=
  match ros with
  | inl r => DO hr <~ hsi_sreg_get hst r;; RET (inl hr) 
  | inr s => RET (inr s)
  end.

Definition hsexec_final (i: instruction) (hst: PTree.t hsval): ?? hsfval := 
  match i with
  | Icall sig ros args res pc => 
    DO svos <~ hsum_left hst ros;;
    DO sargs <~ hlist_args hst args;;
    RET (HScall sig svos sargs res pc)
  | Itailcall sig ros args =>
    DO svos <~ hsum_left hst ros;;
    DO sargs <~ hlist_args hst args;;
    RET (HStailcall sig svos sargs)
  | Ibuiltin ef args res pc =>
    DO sargs <~ hbuiltin_args hst args;;
    RET (HSbuiltin ef sargs res pc)
  | Ijumptable reg tbl =>
    DO sv <~ hsi_sreg_get hst reg;;
    RET (HSjumptable sv tbl)
  | Ireturn or => 
    match or with
    | Some r => DO hr <~ hsi_sreg_get hst r;; RET (HSreturn (Some hr))
    | None => RET (HSreturn None)
    end
  | _ => RET (HSnone)
  end.

Definition init_hsistate_local (_:unit): ?? hsistate_local
  := DO hm <~ hSinit ();;
     RET {| hsi_smem := hm; hsi_ok_lsval := nil; hsi_sreg := PTree.empty hsval |}.

Definition init_hsistate pc: ?? hsistate 
  := DO hst <~ init_hsistate_local ();;
     RET {| hsi_pc := pc; hsi_exits := nil; hsi_local := hst |}.

Definition hsexec (f: function) (pc:node): ?? hsstate :=
  DO path <~ some_or_fail ((fn_path f)!pc) "hsexec.internal_error.1";;
  DO hinit <~ init_hsistate pc;;
  DO hst <~ hsiexec_path path.(psize) f hinit;;
  DO i <~ some_or_fail ((fn_code f)!(hst.(hsi_pc))) "hsexec.internal_error.2";;
  DO ohst <~ hsiexec_inst i hst;;
  match ohst with
  | Some hst' => RET {| hinternal := hst'; hfinal := HSnone |}
  | None => DO hsvf <~ hsexec_final i hst.(hsi_local);;
            RET {| hinternal := hst; hfinal := hsvf |}
  end.

End CanonBuilding.

(*
(** * The simulation test of concrete symbolic execution *)

(* TODO - generalize it with a list of registers to test ? *)
Definition hsilocal_simub (dm: PTree.t node) (f: RTLpath.function) (hst1 hst2: hsistate_local) := OK tt.

Definition revmap_check_single (dm: PTree.t node) (n tn: node) : res unit :=
  match dm ! tn with
  | None => Error (msg "revmap_check_single: no mapping for tn")
  | Some res => if (Pos.eq_dec n res) then OK tt
                else Error (msg "revmap_check_single: n and res do not match")
  end.

(* WARNING: ce code va bouger pas mal quand on aura le hash-consing ! *)
Fixpoint sval_simub (sv1 sv2: sval) :=
  match sv1 with
  | Sinput r =>
      match sv2 with
      | Sinput r' => if (Pos.eq_dec r r') then OK tt else Error (msg "sval_simub: Sinput different registers")
      | _ => Error (msg "sval_simub: Sinput expected")
      end
  | Sop op lsv sm =>
      match sv2 with
      | Sop op' lsv' sm' =>
          if (eq_operation op op') then
            do _ <- list_sval_simub lsv lsv';
            smem_simub sm sm'
          else Error (msg "sval_simub: different operations in Sop")
      | _ => Error (msg "sval_simub: Sop expected")
      end
  | Sload sm trap chk addr lsv =>
      match sv2 with
      | Sload sm' trap' chk' addr' lsv' =>
          if (trapping_mode_eq trap trap') then
            if (chunk_eq chk chk') then
              if (eq_addressing addr addr') then
                do _ <- smem_simub sm sm';
                list_sval_simub lsv lsv'
              else Error (msg "sval_simub: addressings do not match")
            else Error (msg "sval_simub: chunks do not match")
          else Error (msg "sval_simub: trapping modes do not match")
          (* FIXME - should be refined once we introduce non trapping loads *)
      | _ => Error (msg "sval_simub: Sload expected")
      end
  end
with list_sval_simub (lsv1 lsv2: list_sval) :=
  match lsv1 with
  | Snil =>
      match lsv2 with
      | Snil => OK tt
      | _ => Error (msg "list_sval_simub: lists of different lengths (lsv2 is bigger)")
      end
  | Scons sv1 lsv1 =>
      match lsv2 with
      | Snil => Error (msg "list_sval_simub: lists of different lengths (lsv1 is bigger)")
      | Scons sv2 lsv2 =>
          do _ <- sval_simub sv1 sv2;
          list_sval_simub lsv1 lsv2
      end
  end
with smem_simub (sm1 sm2: smem) :=
  match sm1 with
  | Sinit =>
      match sm2 with
      | Sinit => OK tt
      | _ => Error (msg "smem_simub: Sinit expected")
      end
  | Sstore sm chk addr lsv sv =>
      match sm2 with
      | Sstore sm' chk' addr' lsv' sv' => 
          if (chunk_eq chk chk') then
            if (eq_addressing addr addr') then
              do _ <- smem_simub sm sm';
              do _ <- list_sval_simub lsv lsv';
              sval_simub sv sv'
            else Error (msg "smem_simub: addressings do not match")
          else Error (msg "smem_simub: chunks not match")
      | _ => Error (msg "smem_simub: Sstore expected")
      end
  end.

Lemma sval_simub_correct sv1: forall sv2,
  sval_simub sv1 sv2 = OK tt -> sv1 = sv2.
Proof.
  induction sv1 using sval_mut with
    (P0 := fun lsv1 => forall lsv2, list_sval_simub lsv1 lsv2 = OK tt -> lsv1 = lsv2)
    (P1 := fun sm1 => forall sm2, smem_simub sm1 sm2 = OK tt -> sm1 = sm2); simpl; auto.
  (* Sinput *)
  - destruct sv2; try discriminate.
    destruct (Pos.eq_dec r r0); [congruence|discriminate].
  (* Sop *)
  - destruct sv2; try discriminate.
    destruct (eq_operation _ _); [|discriminate]. subst.
    intro. explore. apply IHsv1 in EQ. apply IHsv0 in EQ0. congruence.
  (* Sload *)
  - destruct sv2; try discriminate.
    destruct (trapping_mode_eq _ _); [|discriminate].
    destruct (chunk_eq _ _); [|discriminate].
    destruct (eq_addressing _ _); [|discriminate].
    intro. explore. assert (sm = sm0) by auto. assert (lsv = lsv0) by auto.
    congruence.
  (* Snil *)
  - destruct lsv2; [|discriminate]. congruence.
  (* Scons *)
  - destruct lsv2; [discriminate|]. intro. explore.
    apply IHsv1 in EQ. apply IHsv0 in EQ0. congruence.
  (* Sinit *)
  - destruct sm2; [|discriminate]. congruence.
  (* Sstore *)
  - destruct sm2; [discriminate|].
    destruct (chunk_eq _ _); [|discriminate].
    destruct (eq_addressing _ _); [|discriminate].
    intro. explore.
    assert (sm = sm2) by auto. assert (lsv = lsv0) by auto. assert (sv1 = srce) by auto.
    congruence.
Qed.

Lemma list_sval_simub_correct lsv1: forall lsv2,
  list_sval_simub lsv1 lsv2 = OK tt -> lsv1 = lsv2.
Proof.
  induction lsv1; simpl; auto.
  - destruct lsv2; try discriminate. reflexivity.
  - destruct lsv2; try discriminate. intro. explore.
    apply sval_simub_correct in EQ. assert (lsv1 = lsv2) by auto.
    congruence.
Qed.

Definition hsiexit_simub (dm: PTree.t node) (f: RTLpath.function) (hse1 hse2: hsistate_exit) :=
  if (eq_condition (hsi_cond hse1) (hsi_cond hse2)) then
    do _ <- list_sval_simub (hsi_scondargs hse1) (hsi_scondargs hse2);
    do _ <- hsilocal_simub dm f (hsi_elocal hse1) (hsi_elocal hse2);
    revmap_check_single dm (hsi_ifso hse1) (hsi_ifso hse2)
  else Error (msg "siexit_simub: conditions do not match")
.

Fixpoint hsiexits_simub (dm: PTree.t node) (f: RTLpath.function) (lhse1 lhse2: list hsistate_exit) :=
  match lhse1 with
  | nil =>
      match lhse2 with
      | nil => OK tt
      | _ => Error (msg "siexists_simub: sle1 and sle2 lengths do not match")
      end
  | hse1 :: lhse1 =>
      match lhse2 with
      | nil => Error (msg "siexits_simub: sle1 and sle2 lengths do not match")
      | hse2 :: lhse2 =>
          do _ <- hsiexit_simub dm f hse1 hse2;
          do _ <- hsiexits_simub dm f lhse1 lhse2;
          OK tt
      end
  end.

Definition hsistate_simub (dm: PTree.t node) (f: RTLpath.function) (hst1 hst2: hsistate) :=
  do _ <- hsilocal_simub dm f (hsi_local hst1) (hsi_local hst2);
  do _ <- hsiexits_simub dm f (hsi_exits hst1) (hsi_exits hst2);
  OK tt.

Fixpoint revmap_check_list (dm: PTree.t node) (ln ln': list node): res unit :=
  match ln with
  | nil =>
      match ln' with
      | nil => OK tt
      | _ => Error (msg "revmap_check_list: lists have different lengths")
      end
  | n::ln =>
      match ln' with
      | nil => Error (msg "revmap_check_list: lists have different lengths")
      | n'::ln' => do _ <- revmap_check_single dm n n'; revmap_check_list dm ln ln'
      end
  end.

Definition svos_simub (svos1 svos2: sval + ident) :=
  match svos1 with
  | inl sv1 =>
      match svos2 with
      | inl sv2 => sval_simub sv1 sv2
      | _ => Error (msg "svos_simub: expected sval")
      end
  | inr id1 =>
      match svos2 with
      | inr id2 =>
          if (ident_eq id1 id2) then OK tt
          else Error (msg "svos_simub: ids do not match")
      | _ => Error (msg "svos_simub: expected id")
      end
  end.

Fixpoint builtin_arg_simub (bs bs': builtin_arg sval) :=
  match bs with
  | BA sv =>
      match bs' with
      | BA sv' => sval_simub sv sv'
      | _ => Error (msg "builtin_arg_simub: BA expected")
      end
  | BA_int n =>
      match bs' with
      | BA_int n' => if (Integers.int_eq n n') then OK tt else Error (msg "builtin_arg_simub: integers do not match")
      | _ => Error (msg "buitin_arg_simub: BA_int expected")
      end
  | BA_long n =>
      match bs' with
      | BA_long n' => if (int64_eq n n') then OK tt else Error (msg "builtin_arg_simub: integers do not match")
      | _ => Error (msg "buitin_arg_simub: BA_long expected")
      end
  | BA_float f =>
      match bs' with
      | BA_float f' => if (float_eq f f') then OK tt else Error (msg "builtin_arg_simub: floats do not match")
      | _ => Error (msg "builtin_arg_simub: BA_float expected")
      end
  | BA_single f =>
      match bs' with
      | BA_single f' => if (float32_eq f f') then OK tt else Error (msg "builtin_arg_simub: floats do not match")
      | _ => Error (msg "builtin_arg_simub: BA_single expected")
      end
  | BA_loadstack chk ptr =>
      match bs' with
      | BA_loadstack chk' ptr' =>
          if (chunk_eq chk chk') then
            if (ptrofs_eq ptr ptr') then OK tt
            else Error (msg "builtin_arg_simub: ptr do not match")
          else Error (msg "builtin_arg_simub: chunks do not match")
      | _ => Error (msg "builtin_arg_simub: BA_loadstack expected")
      end
  | BA_addrstack ptr =>
      match bs' with
      | BA_addrstack ptr' => if (ptrofs_eq ptr ptr') then OK tt else Error (msg "builtin_arg_simub: ptr do not match")
      | _ => Error (msg "builtin_arg_simub: BA_addrstack expected")
      end
  | BA_loadglobal chk id ofs =>
      match bs' with
      | BA_loadglobal chk' id' ofs' =>
          if (chunk_eq chk chk') then
            if (ident_eq id id') then
              if (ptrofs_eq ofs ofs') then OK tt
              else Error (msg "builtin_arg_simub: offsets do not match")
            else Error (msg "builtin_arg_simub: identifiers do not match")
          else Error (msg "builtin_arg_simub: chunks do not match")
      | _ => Error (msg "builtin_arg_simub: BA_loadglobal expected")
      end
  | BA_addrglobal id ofs =>
      match bs' with
      | BA_addrglobal id' ofs' =>
          if (ident_eq id id') then
            if (ptrofs_eq ofs ofs') then OK tt
            else Error (msg "builtin_arg_simub: offsets do not match")
          else Error (msg "builtin_arg_simub: identifiers do not match")
      | _ => Error (msg "builtin_arg_simub: BA_addrglobal expected")
      end
  | BA_splitlong lo hi =>
      match bs' with
      | BA_splitlong lo' hi' => do _ <- builtin_arg_simub lo lo'; builtin_arg_simub hi hi'
      | _ => Error (msg "builtin_arg_simub: BA_splitlong expected")
      end
  | BA_addptr b1 b2 =>
      match bs' with
      | BA_addptr b1' b2' => do _ <- builtin_arg_simub b1 b1'; builtin_arg_simub b2 b2'
      | _ => Error (msg "builtin_arg_simub: BA_addptr expected")
      end
  end.

Fixpoint list_builtin_arg_simub lbs1 lbs2 :=
  match lbs1 with
  | nil =>
      match lbs2 with
      | nil => OK tt
      | _ => Error (msg "list_builtin_arg_simub: lists of different lengths (lbs2 is bigger)")
      end
  | bs1::lbs1 =>
      match lbs2 with
      | nil => Error (msg "list_builtin_arg_simub: lists of different lengths (lbs1 is bigger)")
      | bs2::lbs2 =>
          do _ <- builtin_arg_simub bs1 bs2;
          list_builtin_arg_simub lbs1 lbs2
      end
  end.

(* WARNING: ce code va bouger pas mal quand on aura le hash-consing ! *)
Definition sfval_simub (dm: PTree.t node) (f: RTLpath.function) (pc1 pc2: node) (fv1 fv2: sfval) :=
  match fv1 with
  | Snone =>
      match fv2 with
      | Snone => revmap_check_single dm pc1 pc2
      | _ => Error (msg "sfval_simub: Snone expected")
      end
  | Scall sig svos lsv res pc1 =>
      match fv2 with
      | Scall sig2 svos2 lsv2 res2 pc2 =>
          do _ <- revmap_check_single dm pc1 pc2;
          if (signature_eq sig sig2) then
            if (Pos.eq_dec res res2) then
              do _ <- svos_simub svos svos2;
              list_sval_simub lsv lsv2
            else Error (msg "sfval_simub: Scall res do not match")
          else Error (msg "sfval_simub: Scall different signatures")
      | _ => Error (msg "sfval_simub: Scall expected")
      end
  | Stailcall sig svos lsv =>
      match fv2 with
      | Stailcall sig' svos' lsv' =>
          if (signature_eq sig sig') then
            do _ <- svos_simub svos svos';
            list_sval_simub lsv lsv'
          else Error (msg "sfval_simub: signatures do not match")
      | _ => Error (msg "sfval_simub: Stailcall expected")
      end
  | Sbuiltin ef lbs br pc =>
      match fv2 with
      | Sbuiltin ef' lbs' br' pc' =>
          if (external_function_eq ef ef') then
            if (builtin_res_eq_pos br br') then
              do _ <- revmap_check_single dm pc pc';
              list_builtin_arg_simub lbs lbs'
            else Error (msg "sfval_simub: builtin res do not match")
          else Error (msg "sfval_simub: external functions do not match")
      | _ => Error (msg "sfval_simub: Sbuiltin expected")
      end
  | Sjumptable sv ln =>
      match fv2 with
      | Sjumptable sv' ln' =>
          do _ <- revmap_check_list dm ln ln'; sval_simub sv sv'
      | _ => Error (msg "sfval_simub: Sjumptable expected")
      end
  | Sreturn osv =>
      match fv2 with
      | Sreturn osv' =>
          match osv with
          | Some sv =>
              match osv' with
              | Some sv' => sval_simub sv sv'
              | None => Error (msg "sfval_simub sv' expected")
              end
          | None =>
              match osv' with
              | Some sv' => Error (msg "None expected")
              | None => OK tt
              end
          end
      | _ => Error (msg "sfval_simub: Sreturn expected")
      end
  end.

Definition hsstate_simub (dm: PTree.t node) (f: RTLpath.function) (hst1 hst2: hsstate) :=
  do u1 <- hsistate_simub dm f (hinternal hst1) (hinternal hst2);
  do u2 <- sfval_simub dm f (hsi_pc hst1) (hsi_pc hst2) (hfinal hst1) (hfinal hst2);
  OK tt.

Definition simu_check_single (dm: PTree.t node) (f: RTLpath.function) (tf: RTLpath.function) (m: node * node) :=
  let (pc2, pc1) := m in
  match (hsexec f pc1) with
  | None => Error (msg "simu_check_single: hsexec f pc1 failed")
  | Some hst1 =>
      match (hsexec tf pc2) with
      | None => Error (msg "simu_check_single: hsexec tf pc2 failed")
      | Some hst2 => hsstate_simub dm f hst1 hst2
      end
  end.

Fixpoint simu_check_rec (dm: PTree.t node) (f: RTLpath.function) (tf: RTLpath.function) lm :=
  match lm with
  | nil => OK tt
  | m :: lm => do u1 <- simu_check_single dm f tf m;
               do u2 <- simu_check_rec dm f tf lm;
               OK tt
  end.

Definition simu_check (dm: PTree.t node) (f: RTLpath.function) (tf: RTLpath.function) := 
   simu_check_rec dm f tf (PTree.elements dm).
*)


Definition simu_check (dm: PTree.t node) (f: RTLpath.function) (tf: RTLpath.function) := OK tt.

Lemma simu_check_correct dm f tf:
  simu_check dm f tf = OK tt ->
  forall pc1 pc2, dm ! pc2 = Some pc1 ->
  sexec_simu dm f tf pc1 pc2.
Admitted.