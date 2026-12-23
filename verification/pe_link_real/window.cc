// The entry point of programs with /subsystem:windows.
extern "C" {
__declspec(dllimport) void *GetModuleHandleA(const char *);
int __stdcall WinMain(void *, void *, char *, int);
int __stand_in_start(int (*)());
static char none[1];
static int run() { return WinMain(GetModuleHandleA(0), 0, none, 10); }
int WinMainCRTStartup() { return __stand_in_start(run); }
}
