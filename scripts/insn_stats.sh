find $1 -name '*.s'|xargs cut -d '	' -f2|grep -v '^\.' |grep .|grep -v @|grep -v :|sort|uniq -c
