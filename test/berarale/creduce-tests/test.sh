#!/bin/sh

ccomp /home/berarale/CompCert-DIR/CompCert/test/berarale/creduce-tests/jpeg-6b/jcparam.c -freg-renaming 2> file
cat file | grep "failed"
