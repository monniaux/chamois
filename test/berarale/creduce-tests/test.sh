#bin/sh
FILE=sha1.c
CCOMP_OPT=-funrollbody\ 10\ -fif-lift
LOG_FILE=log
CCOMP_FILE=/home/berarale/CompCert-DIR/CompCert/ccomp
$CCOMP_FILE $FILE $CCOMP_OPT > $LOG_FILE 2>&1
grep "simu_check_failure:hrs_sreg_get: dead variable" $LOG_FILE
