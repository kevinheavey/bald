// Custom sections with one name are joined. The host reads them.
#define TEXT(s) __asm__(".section .custom_section.notes,\"\",@\n.ascii \"" s "\"\n.text\n")
TEXT("from the first file;");
int answer(void) { return 1; }
