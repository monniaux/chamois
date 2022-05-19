#bin/sh
FILE=
CCOMP_OPT= -funrollbody 10 -fif-lift
LOG_FILE=log
CCOMP_FILE=/home/berarale/CompCert-DIR/CompCert/ccomp
$CCOMP_FILE $FILE $CCOMP_OPT > $LOG_FILE 2>&1
grep "if_lift: incorrect BTL block for illegal move" $LOG_FILE
