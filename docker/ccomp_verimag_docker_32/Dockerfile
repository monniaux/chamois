FROM ccomp_verimag_dimg_base:moretests

USER root

# ------ Tests dependencies ------
RUN set -x \
  # IA-32 \
  && apt-get install -y gcc-multilib

# ------ Switch back to coq user from coqorg ------

USER coq
