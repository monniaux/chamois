FROM compcert_build_env
COPY --chown=appuser:appuser . CompCert_aarch64
USER root
RUN mkdir /opt/CompCert && chown appuser:appuser /opt/CompCert
USER appuser
RUN eval $(opam config env) && cd CompCert_aarch64 && ./config_aarch64.sh && make && make install
