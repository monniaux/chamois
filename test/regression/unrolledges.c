char a() {
  if (0) {
    for (;;)
      ;
  b:
    for (; a;)
      goto b;
  }
  goto b;
}
