#!/bin/bash

CLEAN=0
while getopts ':c' 'OPTKEY'; do
  case ${OPTKEY} in
    c) CLEAN=1;;
  esac
done

FILES=c/*
CCOMP_BBLOCKS="../../ccomp"
CCOMP_REF="../../../CompCert_master/ccomp"
for f in $FILES
do
  BNAME=$(basename -s .c $f)
  SNAME="$BNAME".s
  SREFNAME="$BNAME"_ref.s
  ./$CCOMP_BBLOCKS -S $f -o $SNAME
  ./$CCOMP_REF -dmach -S $f -o $SREFNAME
  #diff -I '^//*' <(cut -c-5 $SNAME) <(cut -c-5 $SREFNAME) > /dev/null 2>&1 
  diff -I '^//*' $SNAME $SREFNAME > /dev/null 2>&1 

  error=$?
  if [ $error -eq 0 ]
  then
    echo "[$BNAME] OK"
  elif [ $error -eq 1 ]
  then
    echo "[$BNAME] FAIL"
    diff -I '^//*' -y $SNAME $SREFNAME
  else
    echo "[WARNING] There was something wrong with the diff command !"
  fi
done

if [ $CLEAN -eq 1 ]
then
  rm *.s *.mach
fi
