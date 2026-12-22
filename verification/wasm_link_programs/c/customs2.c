__asm__(".section .custom_section.notes,\"\",@\n.ascii \"from the second;\"\n.text\n");
int another(void) { return 2; }
