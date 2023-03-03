	.arch armv8-a
	.file	"mult.c"
	.text
	.align	2
	.global	foo
	.type	foo, %function
foo:
.LFB0:
	.cfi_startproc
	mov	x3, x0
.L2:
	lsl	x2, x1, 3
	sub	x2, x2, x1
	mov	x0, 0
	cmp	x1, x3
	bhi	.L1
.L5:
	add	x0, x0, x2
	add	x1, x1, 3
	add	x2, x2, 21
	cmp	x3, x1
	bcs	.L5
.L1:
	ret
	.cfi_endproc
.LFE0:
	.size	foo, .-foo
	.ident	"GCC: (Ubuntu 9.4.0-1ubuntu1~20.04.1) 9.4.0"
	.section	.note.GNU-stack,"",@progbits
