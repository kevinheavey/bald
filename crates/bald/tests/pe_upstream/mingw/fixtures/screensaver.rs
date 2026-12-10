//! MinGW-w64 t_scrnsave and t_scrnsavw. The library supplies WinMain.
#![no_std]

mod runtime;
use runtime::Handle;

unsafe extern "system" {
    fn DefScreenSaverProc(window: Handle, message: u32, wparam: usize, lparam: isize) -> isize;
    fn EndDialog(dialog: Handle, result: isize) -> i32;
}

#[cfg_attr(wide, unsafe(export_name = "ScreenSaverProcW"))]
#[cfg_attr(not(wide), unsafe(export_name = "ScreenSaverProc"))]
extern "system" fn screen_saver_proc(window: Handle, message: u32, wparam: usize, lparam: isize) -> isize {
    unsafe { DefScreenSaverProc(window, message, wparam, lparam) }
}

#[unsafe(no_mangle)]
extern "system" fn ScreenSaverConfigureDialog(dialog: Handle, message: u32, wparam: usize, _: isize) -> i32 {
    match (message, wparam as u16) {
        (0x0110, _) => 1, // WM_INITDIALOG
        (0x0111, command @ (1 | 2)) => {
            // WM_COMMAND, IDOK or IDCANCEL
            unsafe { EndDialog(dialog, command as isize) };
            1
        }
        _ => 0,
    }
}

#[unsafe(no_mangle)]
extern "system" fn RegisterDialogClasses(_: Handle) -> i32 {
    1
}
