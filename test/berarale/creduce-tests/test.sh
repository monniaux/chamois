#!/bin/sh

/home/berarale/CompCert-DIR/CompCert/ccomp -I /home/berarale/CompCert-DIR/CompCert/test/c -S -static sha1.compcert.c 2> file
cat ./file | grep "unsupported Bcond"
