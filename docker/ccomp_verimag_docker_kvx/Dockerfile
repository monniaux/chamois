FROM ccomp_verimag_dimg_base:moretests

ARG KALRAY_SFTP_PW_FILE
ARG KALRAY_VERSION
ARG KALRAY_FILE=$KALRAY_VERSION.tgz
ARG DEBPATH=$KALRAY_VERSION/ACE-acceleration/ubuntu1804/tools/DEB

COPY $KALRAY_SFTP_PW_FILE .

USER root

# ------ Tests dependencies ------
RUN set -x \
  # KVX \
  # bison, flex, libmpfr-dev, libboost-dev for gappa \
  && apt-get -y install sshpass openssh-client libzip4 lttng-tools liblttng-ctl-dev liblttng-ust-dev babeltrace libzip4 bison flex libmpfr-dev libboost-dev \
  # Kalray tools \
  && sshpass "-f$KALRAY_SFTP_PW_FILE" rsync -e 'ssh -v -o "ConnectionAttempts=10" -o "StrictHostKeyChecking=no"' --progress -a certicompil@pressembois.imag.fr:Kalray/$KALRAY_FILE . \
  && tar -xvzf $KALRAY_FILE $DEBPATH \
  && mkdir download && mv $DEBPATH/*.deb download/ \
  && rm -rf version \
  && (cd download ; rm -f *dkms*.deb *eclipse*.deb *llvm*.deb *board-mgmt* *oce-host* *pocl* *flash-util* *barebox* *-kann-* *-kaf-* *-stb-* *-opencv* *-eigen* *-task* *-blis* *-lz4*) \
  && dpkg -i download/*.deb \
  && rm -rf download

# ------ Switch back to coq user from coqorg & install gappa and flocq ------

USER coq

RUN set -x \
  && opam pin add coq-flocq 4.2.1 --no-action \
  && opam install -y gappa coq-gappa coq-flocq
