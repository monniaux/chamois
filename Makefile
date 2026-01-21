#######################################################################
#                                                                     #
#              The Compcert verified compiler                         #
#                                                                     #
#          Xavier Leroy, INRIA Paris-Rocquencourt                     #
#                                                                     #
#  Copyright Institut National de Recherche en Informatique et en     #
#  Automatique.  All rights reserved.  This file is distributed       #
#  under the terms of the GNU Lesser General Public License as        #
#  published by the Free Software Foundation, either version 2.1 of   #
#  the License, or (at your option) any later version.                #
#  This file is also distributed under the terms of the               #
#  INRIA Non-Commercial License Agreement.                            #
#                                                                     #
#######################################################################

include Makefile.config
include VERSION

BUILDVERSION ?= $(version)
BUILDNR ?= $(buildnr)
TAG ?= $(tag)
BRANCH ?= $(branch)

ifeq ($(wildcard $(ARCH)_$(BITSIZE)),)
ARCHDIRS?=$(ARCH)
else
ARCHDIRS?=$(ARCH)_$(BITSIZE) $(ARCH)
endif

BACKENDLIB?=Asmgenproof0.v Asmgenproof1.v

DIRS := lib lib/Impure common $(ARCHDIRS) scheduling backend cfrontend driver \
	cparser
ifeq ($(CLIGHTGEN),true)
DIRS += export
endif

RECDIRS:=lib common $(ARCHDIRS) scheduling backend cfrontend driver exportclight \
  cparser

COQINCLUDES := $(foreach d, $(DIRS), -R $(d) compcert.$(subst /,.,$d))

ifeq ($(LIBRARY_FLOCQ),local)
DIRS += flocq/Core flocq/Prop flocq/Calc flocq/IEEE754
RECDIRS += flocq
COQINCLUDES += -R flocq Flocq
endif

ifeq ($(LIBRARY_MENHIRLIB),local)
DIRS += MenhirLib
RECDIRS += MenhirLib
COQINCLUDES += -R MenhirLib MenhirLib
endif

# Notes on silenced Coq warnings:
#
# unused-pattern-matching-variable:
#    warning introduced in 8.13
#    the code rewrite that avoids the warning is not desirable
# undeclared-scope:
#    warning introduced in 8.12, addressed in the main CompCert files
#    triggered by MenhirLib, to be solved upstream
# deprecated-instance-without-locality:
#    warning introduced in 8.14
#    triggered by Menhir-generated files, to be solved upstream in Menhir
# deprecated-since-8.19
# deprecated-since-8.20
#    renamings performed in Coq's standard library;
#    using the new names would break compatibility with earlier Coq versions.
# deprecated-from-Coq
#    Rocq wants "From Stdlib Require" while Coq wants "From Coq Require".

COQCOPTS ?= \
  -w -unused-pattern-matching-variable \
  -w -deprecated-since-8.19 \
  -w -deprecated-since-8.20 \
  -w -deprecated-from-Coq

cparser/Parser.vo: COQCOPTS += -w -deprecated-instance-without-locality
MenhirLib/Interpreter.vo: COQCOPTS += -w -undeclared-scope

# Flocq and Menhirlib run into other renaming issues.
# These warnings can only be addressed upstream.

flocq/%.vo: COQCOPTS+=-w -deprecated-syntactic-definition -w -deprecated-since-9.0
MenhirLib/%.vo: COQCOPTS+=-w -deprecated-syntactic-definition -w -deprecated-since-9.0

# For the extraction phase, we silence other warnings:
# change-dir-deprecated:
#    warning introduced in 8.20, no alternative before 8.20
# extraction-default-directory:
#    warning introduced in 8.20, no alternative before 8.20
# deprecated-from-Coq:
#    see above
COQEXTRACTOPTS ?= \
  -w -change-dir-deprecated \
  -w -extraction-default-directory \
  -w -deprecated-from-Coq

ifneq ($(INSTALL_COQDEV),true)
# Disable costly generation of .cmx files, which are not used locally
  COQCOPTS += -w -deprecated-native-compiler-option -native-compiler no
endif

ifneq (,$(TIMING))
  # does this coq version support -time-file ? (Coq >= 8.18)
  ifeq (,$(shell "$(COQBIN)coqc" -time-file /dev/null 2>&1))
    COQCOPTS += -time-file $<.timing
  endif
endif

ifneq (,$(PROFILING))
  # does this coq version dupport -profile ? (Coq >= 8.19)
  ifeq (,$(shell "$(COQBIN)coqc" -profile /dev/null 2>&1))
    COQCOPTS += -profile $<.prof.json
    PROFILE_ZIP = gzip -f $<.prof.json
  else
  endif
endif
PROFILE_ZIP ?= true

COQC=PATH=tools:$$PATH "$(COQBIN)coqc" -q $(COQINCLUDES) $(COQCOPTS)

COQDEP="$(COQBIN)coqdep" $(COQINCLUDES)
COQDOC="$(COQBIN)coqdoc"
COQEXEC="$(COQBIN)coqtop" $(COQINCLUDES) $(COQEXTRACTOPTS) -batch -load-vernac-source
COQCHK="$(COQBIN)coqchk" $(COQINCLUDES)
COQ2HTML=coq2html
MENHIR=menhir
CP=cp

VPATH=$(DIRS)
GPATH=$(DIRS)

# Flocq

ifeq ($(LIBRARY_FLOCQ),local)
FLOCQ=\
  Raux.v Zaux.v Defs.v Digits.v Float_prop.v FIX.v FLT.v FLX.v FTZ.v \
  Generic_fmt.v Round_pred.v Round_NE.v Ulp.v Core.v \
  Bracket.v Div.v Operations.v Plus.v Round.v Sqrt.v \
  Div_sqrt_error.v Mult_error.v Plus_error.v \
  Relative.v Sterbenz.v Round_odd.v Double_rounding.v \
  BinarySingleNaN.v Binary.v Bits.v
else
FLOCQ=
endif

# General-purpose libraries (in lib/)

VLIB=Axioms.v Coqlib.v Intv.v Maps.v Heaps.v Lattice.v Ordered.v \
  HashedSet.v DecBoolOps.v \
  Iteration.v Zbits.v Integers.v Archi.v IEEE754_extra.v Floats.v \
  Parmov.v UnionFind.v Wfsimpl.v \
  Postorder.v FSetAVLplus.v IntvSets.v Decidableplus.v BoolEqual.v \
  OptionMonad.v BPSet.v\
  ImpConfig.v  ImpExtern.v  ImpIO.v     ImpMonads.v \
  ImpCore.v    ImpHCons.v   ImpLoops.v  ImpPrelude.v

# Parts common to the front-ends and the back-end (in common/)

COMMON=Errors.v AST.v Linking.v \
  Events.v Globalenvs.v Memdata.v Memtype.v Memory.v \
  Values.v Smallstep.v Behaviors.v Switch.v Determinism.v Unityping.v \
  Separation.v Builtins0.v Builtins1.v Builtins.v Memcpy.v

# Back-end modules (in backend/, $(ARCH)/)

BACKEND=\
  Cminor.v Cminortyping.v  Op.v CminorSel.v OpHelpers.v OpHelpersproof.v \
  SelectOp.v SelectDiv.v SplitLong.v SelectLong.v Selection.v \
  SelectOpproof.v SelectDivproof.v SplitLongproof.v \
  SelectLongproof.v Selectionproof.v \
  Registers.v RTL.v \
  RTLgen.v RTLgenspec.v RTLgenproof.v \
  Tailcall.v Tailcallproof.v \
  Tailrec.v Tailrecproof.v \
  Inlining.v Inliningspec.v Inliningproof.v \
  Profiling.v Profilingproof.v \
  ProfilingExploit.v ProfilingExploitproof.v \
  Renumber.v Renumberproof.v \
  Duplicate.v Duplicateproof.v Duplicatepasses.v \
  RTLtyping.v \
  Kildall.v Liveness.v \
  AnalysisDomain.v RTL_AnalysisLib.v \
  ValueDomain.v ValueAOp.v ValueAnalysis.v \
  ZIntervalDomain.v ZIntervalAOp.v ZIntervalAnalysis.v \
  IntPromotionCommon.v IntPromotion.v \
  RTL_ZIntervalAnalysis.v IntervalpropOp.v IntervalpropOpproof.v Intervalprop.v  Intervalpropproof.v \
  ConstpropOp.v Constprop.v ConstpropOpproof.v Constpropproof.v \
  CSEdomain.v CombineOp.v CSE.v CombineOpproof.v CSEproof.v \
  CSE2deps.v CSE2depsproof.v \
  CSE2.v CSE2proof.v PAC.v \
  CSE3analysis.v CSE3analysisproof.v CSE3.v CSE3proof.v \
  KillUselessMoves.v KillUselessMovesproof.v \
  NeedDomain.v NeedOp.v Deadcode.v Deadcodeproof.v \
  Unusedglob.v Unusedglobproof.v \
  Machregs.v Locations.v Conventions1.v Conventions.v LTL.v \
  ForwardMoves.v ForwardMovesproof.v \
  Allnontrap.v Allnontrapproof.v \
  RTLpast.v RTLfault.v \
  Canary.v Canaryproof.v \
  CounterMeasures.v \
  ExpandObserve.v ExpandObserveproof.v \
  CFC.v CFCproof.v CFCsecurity.v \
  IPCFC.v IPCFCproof.v IPCFCsecurity.v \
  Allocation.v Allocationproof.v \
  LTLTunneling.v LTLTunnelingproof.v \
  RTLTunneling.v RTLTunnelingproof.v \
  Linear.v Lineartyping.v \
  Linearize.v Linearizeproof.v \
  CleanupLabels.v CleanupLabelsproof.v \
  Debugvar.v Debugvarproof.v \
  Mach.v \
  Bounds.v Stacklayout.v Stacking.v Stackingproof.v \
  Asm.v Asmgen.v Asmgenproof.v Asmaux.v \
  MultiFixpoint.v \
  IPass.v \
  $(BACKENDLIB)

BTL= \
  BTL.v BTLmatchRTL.v BTLtoRTL.v BTLtoRTLproof.v RTLtoBTL.v RTLtoBTLproof.v \
  BTLpasses.v BTL_BlockSimulation.v BTL_BlockSimulationproof.v\
  BTL_Invariants.v BTL_SEtheory.v BTL_SEsimuref.v \
  BTL_SEimpl_prelude.v BTL_SEimpl_SI.v BTL_SEimpl_SE.v BTL_SEimpl_check.v \
  BTL_AnalysisLib.v BTL_ValueAnalysis.v BTL_ZIntervalAnalysis.v \
  BTL_ResetAnnots.v BTL_SEsimplifyMem.v BTL_XP_Monad.v BTL_XP_Monadproof.v \
  BTL_SEsimplify.v BTL_SEsimplifyproof.v \
	BTL_ExpanseMemcpy.v BTL_ExpanseMemcpyproof.v

# C front-end modules (in cfrontend/)

CFRONTEND=Ctypes.v Cop.v Csyntax.v Csem.v Ctyping.v Cstrategy.v Cexec.v \
  Initializers.v Initializersproof.v \
  SimplExpr.v SimplExprspec.v SimplExprproof.v \
  Clight.v ClightBigstep.v SimplLocals.v SimplLocalsproof.v \
  Cshmgen.v Cshmgenproof.v \
  Csharpminor.v Cminorgen.v Cminorgenproof.v

# Parser

PARSER=Cabs.v Parser.v

# MenhirLib

ifeq ($(LIBRARY_MENHIRLIB),local)
MENHIRLIB=Alphabet.v Automaton.v Grammar.v Interpreter_complete.v \
  Interpreter_correct.v Interpreter.v Main.v Validator_complete.v \
  Validator_safe.v Validator_classes.v
else
MENHIRLIB=
endif

# Putting everything together (in driver/)

DRIVER=Compopts.v Compiler.v Complements.v

# Library for .v files generated by clightgen

ifeq ($(CLIGHTGEN),true)
EXPORTLIB=Ctypesdefs.v Clightdefs.v Csyntaxdefs.v
else
EXPORTLIB=
endif

# All source files

FILES=$(VLIB) $(COMMON) $(BACKEND) $(BTL) $(CFRONTEND) $(DRIVER) $(FLOCQ) \
  $(MENHIRLIB) $(PARSER) $(EXPORTLIB)

# Generated source files

GENERATED=\
  $(ARCH)/IntervalpropOp.v \
  $(ARCH)/ConstpropOp.v $(ARCH)/SelectOp.v $(ARCH)/SelectLong.v \
  backend/SelectDiv.v backend/SplitLong.v \
  cparser/Parser.v

all:
	@test -f .depend || $(MAKE) depend
	$(MAKE) proof
	$(MAKE) extraction
	$(MAKE) ccomp
	$(MAKE) ccomp.byte
ifeq ($(HAS_RUNTIME_LIB),true)
	$(MAKE) runtime
endif
ifeq ($(CLIGHTGEN),true)
	$(MAKE) clightgen
endif
ifeq ($(INSTALL_COQDEV),true)
	$(MAKE) compcert.config
endif

proof: $(FILES:.v=.vo)

extraction: extraction/STAMP

extraction/STAMP: $(FILES:.v=.vo) extraction/extraction.v $(ARCH)/extractionMachdep.v
	rm -f extraction/*.ml extraction/*.mli
	$(COQEXEC) extraction/extraction.v
	@if grep 'AXIOM TO BE REALIZED' extraction/*.ml; then \
            echo "An error occured during extraction to OCaml code."; \
            echo "Check the versions of Flocq and MenhirLib used."; \
            exit 2; \
         fi
	touch extraction/STAMP

.depend.extr: extraction/STAMP tools/modorder driver/Version.ml
	$(MAKE) -f Makefile.extr depend

ccomp: .depend.extr compcert.ini driver/Version.ml FORCE
	$(MAKE) -f Makefile.extr ccomp
ccomp.byte: .depend.extr compcert.ini driver/Version.ml FORCE
	$(MAKE) -f Makefile.extr ccomp.byte

# DM force compilation without checking dependencies
ccomp.force: .depend.extr compcert.ini driver/Version.ml FORCE
	$(MAKE) -f Makefile.extr ccomp.force

clightgen: .depend.extr compcert.ini driver/Version.ml FORCE
	$(MAKE) -f Makefile.extr clightgen
clightgen.byte: .depend.extr compcert.ini driver/Version.ml FORCE
	$(MAKE) -f Makefile.extr clightgen.byte

runtime:
	$(MAKE) -C runtime

FORCE:

.PHONY: proof extraction runtime FORCE

OCAML_FILES_DOC=scheduling/LazyCodeCore.ml scheduling/LazyCodeOracle.ml \
	scheduling/BTL_BlockOptimizer.ml \
	scheduling/BTL_BlockOptimizeraux.ml scheduling/InstructionScheduler.mli \
	scheduling/BTLcommonaux.ml scheduling/BTL_IfLiftingOracle.ml \
	scheduling/BTL_Liveness.ml scheduling/BTL_RegisterRenaming.ml \
	scheduling/BTL_Renumber.ml scheduling/BTL_SyntheticNodes.ml \
	scheduling/BTLtoRTLaux.ml scheduling/RTLtoBTLaux.ml \
	scheduling/BTLtypes.ml scheduling/PrepassSchedulingOracleDeps.ml \
	scheduling/PrintBTL.ml scheduling/StoreMotionOracle.ml \
	lib/bitv.mli \
	backend/CSE3analysisaux.ml backend/Duplicateaux.ml \
	backend/CFCaux.ml \
	$(ARCH)/LazyCodeBackend.ml $(ARCH)/OpWeights.ml \
	$(ARCH)/ExpansionOracle.ml $(ARCH)/IntPromotionOracle.ml \
	$(ARCH)/PrepassSchedulingOracle.ml

DIRS_INCLUDES=$(foreach DIR,$(DIRS),-I $(DIR))

documentation: $(FILES)
	mkdir -p doc/html
	mkdir -p doc/html/ocaml
	rm -f doc/html/*.html
	rm -f doc/html/ocaml/*
	./ccomp -help-chamois-html > doc/html/index-chamois-opts.html
	ocamldoc -html $(OCAML_FILES_DOC) -d doc/html/ocaml -I extraction $(DIRS_INCLUDES) -hide-warnings
	$(COQ2HTML) -d doc/html/ -base compcert -short-names \
	  $(patsubst %, %/*.glob, $(DIRS)) \
          $(filter-out cparser/Parser.v, $^)

tools/ndfun: tools/ndfun.ml
ifeq ($(OCAML_NATIVE_COMP),true)
	ocamlopt -o tools/ndfun -I +str str.cmxa tools/ndfun.ml
else
	ocamlc -o tools/ndfun -I +str str.cma tools/ndfun.ml
endif

tools/compiler_expand: tools/compiler_expand.ml
ifeq ($(OCAML_NATIVE_COMP),true)
	ocamlopt -o $@ $+
else
	ocamlc -o $@ $+
endif

tools/modorder: tools/modorder.ml
ifeq ($(OCAML_NATIVE_COMP),true)
	ocamlopt -o tools/modorder -I +str str.cmxa tools/modorder.ml
else
	ocamlc -o tools/modorder -I +str str.cma tools/modorder.ml
endif

tools/gappa:
	echo "#!/bin/sh" > $@
	echo -n "exec " >> $@
	which gappa | tr -d '\n' >> $@
	echo ' -Eprecision=100 "$$@"' >> $@
	chmod a+rx $@

latexdoc:
	cd doc; $(COQDOC) --latex -o doc/doc.tex -g $(FILES)

%.vo: %.v tools/gappa
	@rm -f doc/$(*F).glob
	@echo "COQC $*.v"
	@$(COQC) $*.v
	@$(PROFILE_ZIP)

%.v: %.vp tools/ndfun
	@rm -f $*.v
	@echo "Preprocessing $*.vp"
	@tools/ndfun $*.vp > $*.v || { rm -f $*.v; exit 2; }
	@chmod a-w $*.v

# this trick aims to allow extraction to depend on the target processor
# (currently: export extra Coq-functions for OCaml code, depending on the target)
extraction/extraction.v: Makefile extraction/extraction.vexpand
	(echo "(* WARNING: this file is generated from extraction.vexpand *)"; \
	 echo "(* by the Makefile -- target \"extraction/extraction.v\"   *)"; \
	 cat extraction/extraction.vexpand; \
	 echo "$(EXTRA_EXTRACTION)"; \
	 echo ".") > extraction/extraction.v

driver/Compiler.v: driver/Compiler.vexpand tools/compiler_expand
	tools/compiler_expand driver/Compiler.vexpand $@

compcert.ini: Makefile.config
	(echo "stdlib_path=$(RELLIBDIR)"; \
         echo "prepro=$(CPREPRO)"; \
         echo "linker=$(CLINKER)"; \
         echo "asm=$(CASM)"; \
	 echo "prepro_options=$(CPREPRO_OPTIONS)";\
	 echo "asm_options=$(CASM_OPTIONS)";\
	 echo "linker_options=$(CLINKER_OPTIONS)";\
         echo "arch=$(ARCH)"; \
         echo "model=$(MODEL)"; \
	       echo "os=$(OS)"; \
         echo "abi=$(ABI)"; \
         echo "endianness=$(ENDIANNESS)"; \
         echo "system=$(SYSTEM)"; \
         echo "has_runtime_lib=$(HAS_RUNTIME_LIB)"; \
         echo "has_standard_headers=$(HAS_STANDARD_HEADERS)"; \
         echo "asm_supports_cfi=$(ASM_SUPPORTS_CFI)"; \
	 echo "response_file_style=$(RESPONSEFILE)"; \
	 echo "pic_supported=$(PIC_SUPPORTED)") \
        > compcert.ini

compcert.config: Makefile.config
	(echo "# CompCert configuration parameters"; \
        echo "COMPCERT_ARCH=$(ARCH)"; \
        echo "COMPCERT_MODEL=$(MODEL)"; \
        echo "COMPCERT_ABI=$(ABI)"; \
        echo "COMPCERT_ENDIANNESS=$(ENDIANNESS)"; \
        echo "COMPCERT_BITSIZE=$(BITSIZE)"; \
        echo "COMPCERT_SYSTEM=$(SYSTEM)"; \
        echo "COMPCERT_VERSION=$(BUILDVERSION)"; \
        echo "COMPCERT_BUILDNR=$(BUILDNR)"; \
        echo "COMPCERT_TAG=$(TAG)"; \
        echo "COMPCERT_BRANCH=$(BRANCH)" \
        ) > compcert.config

driver/Version.ml: VERSION
	(echo 'let version = "$(BUILDVERSION)"'; \
         echo 'let buildnr = "$(BUILDNR)"'; \
         echo 'let tag = "$(TAG)"'; \
         echo 'let branch = "$(BRANCH)"') > driver/Version.ml

cparser/Parser.v: cparser/Parser.vy
	@rm -f $@
	$(MENHIR) --coq --coq-no-version-check cparser/Parser.vy
	@chmod a-w $@

depend: $(GENERATED) depend1

depend1: $(FILES)
	@echo "Analyzing Coq dependencies"
	@$(COQDEP) $^ > .depend

install:
	install -d $(DESTDIR)$(BINDIR)
	install -m 0755 ./ccomp $(DESTDIR)$(BINDIR)
	install -d $(DESTDIR)$(SHAREDIR)
	install -m 0644 ./compcert.ini $(DESTDIR)$(SHAREDIR)
	install -d $(DESTDIR)$(MANDIR)/man1
	install -m 0644 ./doc/ccomp.1 $(DESTDIR)$(MANDIR)/man1
	$(MAKE) -C runtime install
ifeq ($(CLIGHTGEN),true)
	install -m 0755 ./clightgen $(DESTDIR)$(BINDIR)
endif
ifeq ($(INSTALL_COQDEV),true)
	install -d $(DESTDIR)$(COQDEVDIR)
	for d in $(DIRS); do \
          set -e; \
          install -d $(DESTDIR)$(COQDEVDIR)/$$d; \
          install -m 0644 $$d/*.v $$d/*.vo $$d/*.glob $(DESTDIR)$(COQDEVDIR)/$$d/; \
          if test -d $$d/.coq-native; then \
            install -d $(DESTDIR)$(COQDEVDIR)/$$d/.coq-native; \
            install -m 0644 $$d/.coq-native/* $(DESTDIR)$(COQDEVDIR)/$$d/.coq-native/; \
          fi \
	done
	install -m 0644 ./VERSION $(DESTDIR)$(COQDEVDIR)
	install -m 0644 ./compcert.config $(DESTDIR)$(COQDEVDIR)
	@(echo "To use, pass the following to coq_makefile or add the following to _CoqProject:"; echo "-R $(COQDEVDIR) compcert") > $(DESTDIR)$(COQDEVDIR)/README
endif


clean:
	rm -f $(patsubst %, %/*.vo*, $(DIRS))
	rm -f $(patsubst %, %/.*.aux, $(DIRS))
	rm -rf $(patsubst %, %/.coq-native, $(DIRS))
	rm -f $(patsubst %, %/*.glob, $(DIRS))
	rm -rf doc/html
	rm -f driver/Version.ml driver/Compiler.v
	rm -f compcert.ini compcert.config
	rm -f extraction/STAMP extraction/*.ml extraction/*.mli .depend.extr extraction/extraction.v
	rm -f tools/ndfun tools/modorder tools/compiler_expand tools/*.cm? tools/*.o tools/gappa
	rm -f $(GENERATED) .depend
	rm -f .lia.cache
	$(MAKE) -f Makefile.extr clean
	$(MAKE) -C runtime clean

distclean:
	$(MAKE) clean
	rm -f Makefile.config

check-admitted: $(FILES)
	@if grep -w 'admit\|Admitted\|ADMITTED' **/*.v ; then exit 1; else echo "Nothing admitted."; fi

check-admitted-full:
	@if grep -w 'admit\|Admitted\|ADMITTED' **/*.v ; then exit 1; else echo "Nothing admitted."; fi

check-proof: $(FILES)
	$(COQCHK) -o compcert.driver.Complements

print-includes:
	@echo $(COQINCLUDES)

CoqProject:
	@echo $(COQINCLUDES) > _CoqProject

-include .depend

FORCE:
