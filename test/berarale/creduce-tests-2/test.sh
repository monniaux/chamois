#!/bin/sh

/home/berarale/CompCert-DIR/CompCert/ccomp -I /home/berarale/CompCert-DIR/CompCert/test/spass -S -static -fstruct-passing iaparser.c 2> file
cat ./file | grep "has failed"
