ARG COQVER="8.20.1-ocaml-4.14.2-flambda"

FROM coqorg/coq:${COQVER}

USER root
ARG WD="/wd"
WORKDIR $WD

# ------ GCC tests ------
ARG GCCTXZ="https://ftp.lip6.fr/pub/gcc/releases/gcc-12.2.0/gcc-12.2.0.tar.xz"

RUN set -x \
  && curl -o gcc.tar.xz $GCCTXZ \
  && tar --strip-components=4 --xz -xf gcc.tar.xz gcc-12.2.0/gcc/testsuite/gcc.c-torture/compile gcc-12.2.0/gcc/testsuite/gcc.c-torture/execute

# ------ Csmith tests ------
ARG CSMITHTGZ="csmith-2.3.0.tar.gz"

RUN set -x \
  && curl -L -o $CSMITHTGZ https://github.com/csmith-project/csmith/archive/refs/tags/$CSMITHTGZ \
  && tar xfz $CSMITHTGZ \
  && cd csmith-csmith-2.3.0 && ./configure --prefix=$WD/csmith && make install

# ------ Yarpgen tests ------
ARG YARPGENTGZ="yarpgen_v1.1.tar.gz"

RUN set -x \
  && curl -L -o $YARPGENTGZ https://github.com/intel/yarpgen/archive/v1.1.tar.gz \
  && tar xfz $YARPGENTGZ \
  && make CXX=g++ -C yarpgen-1.1

# ------ CCG tests ------
ARG CCGCOMMIT="108f4304f9b2f187173a44749b56b3eb64dd4590"

RUN set -x \
  && git clone https://github.com/Mrktn/ccg.git \
	&& cd ccg && git checkout $CCGCOMMIT && make

# ------ Intel Software Dev. Emulator tests ------
ARG SDETXZ="sde-external-9.33.0-2024-01-07-lin.tar.xz"

RUN set -x \
  && mkdir sde && cd sde \
  && curl -L -o $SDETXZ https://downloadmirror.intel.com/813591/$SDETXZ \
  && tar --strip-components=1 --xz -xf $SDETXZ

# ------ c-testsuite ------
ARG CTESTSUITECOMMIT="5c7275656d751de0e68b2d340a95b5681858ed07"

RUN set -x \
  && git clone https://github.com/c-testsuite/c-testsuite \
  && cd c-testsuite && git checkout $CTESTSUITECOMMIT
  
# ------ Give permissions ------

RUN chown -R coq $WD

# ------ Tests dependencies ------
RUN set -x \
  && apt-get -o Acquire::Check-Valid-Until=false -o Acquire::Check-Date=false update \
  # General stuff \
  && apt-get install -y qemu-user

# ------ opam config (switch back to coq user from coqorg) ------
USER coq

RUN set -x \
  && opam install -y menhir \
  && opam repo add coq-released https://coq.inria.fr/opam/released \
  && opam install -y coq-coq2html
