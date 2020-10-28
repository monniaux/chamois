int main()
{
  int x = 6, y = 4;
  x = x^y;
  y = x^876987^x | y << 42;

	return ~x^y;
}
