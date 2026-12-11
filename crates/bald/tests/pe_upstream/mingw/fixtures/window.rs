//! MinGW-w64 t_winmain: GUI startup with user32 and gdi32 imports.
#![no_std]

mod runtime;

use core::ffi::c_char;
use core::mem::{MaybeUninit, size_of};
use core::ptr::{null, null_mut};
use runtime::Handle;

type WindowProc = extern "system" fn(Handle, u32, usize, isize) -> isize;

#[repr(C)]
struct WindowClass {
    size: u32,
    style: u32,
    procedure: WindowProc,
    class_extra: i32,
    window_extra: i32,
    instance: Handle,
    icon: Handle,
    cursor: Handle,
    background: Handle,
    menu: *const c_char,
    name: *const c_char,
    small_icon: Handle,
}

#[repr(C)]
struct Paint {
    dc: Handle,
    erase: i32,
    rect: [i32; 4],
    restore: i32,
    update: i32,
    reserved: [u8; 32],
}

#[repr(C)]
struct Message {
    window: Handle,
    id: u32,
    wparam: usize,
    lparam: isize,
    time: u32,
    point: [i32; 2],
    private: u32,
}

unsafe extern "system" {
    fn BeginPaint(window: Handle, paint: *mut Paint) -> Handle;
    fn EndPaint(window: Handle, paint: *const Paint) -> i32;
    fn PostQuitMessage(status: i32);
    fn DefWindowProcA(window: Handle, message: u32, wparam: usize, lparam: isize) -> isize;
    fn LoadIconA(instance: Handle, name: *const c_char) -> Handle;
    fn LoadCursorA(instance: Handle, name: *const c_char) -> Handle;
    fn GetStockObject(object: i32) -> Handle;
    fn RegisterClassExA(class: *const WindowClass) -> u16;
    fn CreateWindowExA(
        extended_style: u32,
        class: *const c_char,
        title: *const c_char,
        style: u32,
        x: i32,
        y: i32,
        width: i32,
        height: i32,
        parent: Handle,
        menu: Handle,
        instance: Handle,
        param: Handle,
    ) -> Handle;
    fn ShowWindow(window: Handle, show: i32) -> i32;
    fn GetMessageA(message: *mut Message, window: Handle, first: u32, last: u32) -> i32;
    fn TranslateMessage(message: *const Message) -> i32;
    fn DispatchMessageA(message: *const Message) -> isize;
    fn CreateSolidBrush(color: u32) -> Handle;
    fn Rectangle(dc: Handle, left: i32, top: i32, right: i32, bottom: i32) -> i32;
    fn TextOutA(dc: Handle, x: i32, y: i32, text: *const c_char, length: i32) -> i32;
    fn SelectObject(dc: Handle, object: Handle) -> Handle;
    fn DeleteObject(object: Handle) -> i32;
    fn Ellipse(dc: Handle, left: i32, top: i32, right: i32, bottom: i32) -> i32;
    fn Arc(dc: Handle, left: i32, top: i32, right: i32, bottom: i32, x0: i32, y0: i32, x1: i32, y1: i32) -> i32;
    fn SetPixel(dc: Handle, x: i32, y: i32, color: u32) -> u32;
    fn MoveToEx(dc: Handle, x: i32, y: i32, previous: *mut [i32; 2]) -> i32;
    fn LineTo(dc: Handle, x: i32, y: i32) -> i32;
}

fn draw(dc: Handle) {
    unsafe {
        let brush = CreateSolidBrush(0x0000ffff);
        Rectangle(dc, 10, 10, 110, 110);
        TextOutA(dc, 15, 45, c"Hello, World!".as_ptr(), 13);
        let old = SelectObject(dc, brush);
        Ellipse(dc, 100, 100, 200, 200);
        Arc(dc, 120, 120, 180, 180, 100, 200, 200, 200);
        SetPixel(dc, 130, 140, 0);
        SetPixel(dc, 170, 140, 0);
        MoveToEx(dc, 150, 100, null_mut());
        LineTo(dc, 145, 90);
        LineTo(dc, 155, 80);
        LineTo(dc, 150, 75);
        SelectObject(dc, old);
        DeleteObject(brush);
    }
}

extern "system" fn window_proc(window: Handle, message: u32, wparam: usize, lparam: isize) -> isize {
    match message {
        0x000f => unsafe {
            // WM_PAINT
            let mut paint = MaybeUninit::<Paint>::uninit();
            let dc = BeginPaint(window, paint.as_mut_ptr());
            draw(dc);
            EndPaint(window, paint.as_ptr());
            0
        },
        0x0002 => {
            // WM_DESTROY
            unsafe { PostQuitMessage(0) };
            0
        }
        _ => unsafe { DefWindowProcA(window, message, wparam, lparam) },
    }
}

#[unsafe(no_mangle)]
extern "system" fn WinMain(instance: Handle, _: Handle, _: *const c_char, show: i32) -> i32 {
    let title = c"WinMain".as_ptr();
    let predefined_icon = 32512usize as *const c_char;
    unsafe {
        let icon = LoadIconA(null_mut(), predefined_icon);
        let class = WindowClass {
            size: size_of::<WindowClass>() as u32,
            style: 0x002b, // CS_OWNDC | CS_VREDRAW | CS_HREDRAW | CS_DBLCLKS
            procedure: window_proc,
            class_extra: 0,
            window_extra: 0,
            instance,
            icon,
            cursor: LoadCursorA(null_mut(), predefined_icon),
            background: GetStockObject(0), // WHITE_BRUSH
            menu: null(),
            name: title,
            small_icon: icon,
        };
        if RegisterClassExA(&class) == 0 {
            return 0;
        }
        let window = CreateWindowExA(
            0,
            title,
            title,
            0x00cf0000,
            i32::MIN,
            i32::MIN,
            250,
            250,
            null_mut(),
            null_mut(),
            instance,
            null_mut(),
        );
        ShowWindow(window, show);
        let mut message = MaybeUninit::<Message>::uninit();
        loop {
            let status = GetMessageA(message.as_mut_ptr(), null_mut(), 0, 0);
            if status <= 0 {
                return if status == 0 { message.assume_init().wparam as i32 } else { 1 };
            }
            TranslateMessage(message.as_ptr());
            DispatchMessageA(message.as_ptr());
        }
    }
}
