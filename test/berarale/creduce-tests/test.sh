#/bin/sh

ccomp -freg-renaming 2> file
cat file | grep "failed"
