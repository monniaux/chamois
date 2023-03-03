	.file	"mult.c"
	.text
	.globl	foo
	.type	foo, @function
foo:
.LFB0:
	.cfi_startproc
	endbr64
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rsp, %rbp
	.cfi_def_cfa_register 6
	movq	%rdi, -24(%rbp)
	movq	%rsi, -32(%rbp)
.L2:
	movq	$0, -16(%rbp)
	movq	$7, -8(%rbp)
	nop
.L3:
	movq	-32(%rbp), %rax
	cmpq	-24(%rbp), %rax
	jbe	.L4
	movq	-16(%rbp), %rax
	jmp	.L6
.L4:
	movq	-32(%rbp), %rax
	imulq	-8(%rbp), %rax
	addq	%rax, -16(%rbp)
	addq	$3, -32(%rbp)
	jmp	.L3
.L6:
	popq	%rbp
	.cfi_def_cfa 7, 8
	ret
	.cfi_endproc
.LFE0:
	.size	foo, .-foo
	.ident	"GCC: (Ubuntu 11.3.0-1ubuntu1~22.04) 11.3.0"
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a"
	.align 8
	.long	1f - 0f
	.long	4f - 1f
	.long	5
0:
	.string	"GNU"
1:
	.align 8
	.long	0xc0000002
	.long	3f - 2f
2:
	.long	0x3
3:
	.align 8
4:
