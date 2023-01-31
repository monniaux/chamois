FROM ccomp_verimag_dimg_base

USER root

# ------ Tests dependencies ------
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
  # RISC-V 32 and 64 \
  && apt-get install -y gcc-riscv64-linux-gnu \
  # KVX \
  # bison, flex, libmpfr-dev, libboost-dev for gappa \
  && apt-get -y install sshpass openssh-client libzip4 lttng-tools liblttng-ctl-dev liblttng-ust-dev babeltrace libzip4 bison flex libmpfr-dev libboost-dev

# ------ Switch back to coq user from coqorg ------

USER coq
