FROM ccomp_verimag_dimg_base:moretests

ARG WD
ARG NJOBS
ARG RV32_DIR
ARG RV32_GIT="riscv-gnu-toolchain"
ARG RV32_URL="https://github.com/riscv/"
USER root

# ------ Tests dependencies ------

# temporary fixup, see
# https://github.com/riscv-collab/riscv-gnu-toolchain/issues/1669

RUN set -x \
  # ARMv8 \
  && apt-get install -y gcc-aarch64-linux-gnu \
  # ARMv7 \
  && apt-get install -y gcc-arm-linux-gnueabihf libc6-dev-armhf-cross \
  # ARM old \
  && apt-get install -y gcc-arm-linux-gnueabi libc6-dev-armel-cross \
  # PPC 32 \
  && apt-get install -y gcc-powerpc-linux-gnu \
  # PPC 64 \
  && apt-get install -y gcc-powerpc64-linux-gnu \
  # RISC-V 64 \
  && apt-get install -y gcc-riscv64-linux-gnu \
  # RISC-V 32 \
  && apt-get -y install autoconf automake autotools-dev python3 libmpc-dev libmpfr-dev libgmp-dev gawk build-essential bison flex texinfo gperf libtool patchutils bc zlib1g-dev libexpat-dev ninja-build \
  && git clone $RV32_URL/$RV32_GIT && cd $RV32_GIT \
  && sed -i '/shallow = true/d' .gitmodules \
  && sed -i 's/--depth 1//g' Makefile.in \
  && mkdir $RV32_DIR && chown -R coq $RV32_DIR \
  && ./configure --prefix=$WD/$RV32_DIR --with-arch=rv32gc --with-abi=ilp32d && make -j $NJOBS linux && cd .. && rm -rf $RV32_GIT \
  && cd $WD \
  # KVX \
  # bison, flex, libmpfr-dev, libboost-dev for gappa \
  && apt-get -y install sshpass openssh-client libzip4 lttng-tools liblttng-ctl-dev liblttng-ust-dev babeltrace libzip4 libboost-dev

# ------ Switch back to coq user from coqorg ------

USER coq
ENV PATH="${PATH}:$WD/$RV32_DIR/bin"
