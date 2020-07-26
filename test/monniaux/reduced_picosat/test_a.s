	.text
	.global	dummyload
	.type	dummyload, @function
dummyload:
	make	$r0 = 0
	;;
	ld.s	$r0 = -8[$r0]
	ret
	;;
	.size	dummyload, .-dummyload
