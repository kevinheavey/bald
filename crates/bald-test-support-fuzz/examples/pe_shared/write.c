__declspec(dllimport) void __stdcall ExitProcess(unsigned);
__declspec(dllimport) void *__stdcall GetStdHandle(unsigned);
__declspec(dllimport) int __stdcall WriteFile(void *, const void *, unsigned, unsigned *, void *);
static void put(const char *text, unsigned length) {
  unsigned written;
  WriteFile(GetStdHandle(-11), text, length, &written, 0);
}
static void put_number(int value) {
  char digits[12];
  unsigned at = sizeof digits;
  unsigned magnitude = value < 0 ? -value : value;
  do { digits[--at] = '0' + magnitude % 10; magnitude /= 10; } while (magnitude);
  if (value < 0) digits[--at] = '-';
  put(digits + at, sizeof digits - at);
  put(" ", 1);
}
