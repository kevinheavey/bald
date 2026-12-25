"""Observe the allocator inside lay_out in a private instrumented build."""
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent

ACCESSOR = """
impl Own {
    pub fn verification_rooms(&self, kinds: &[usize]) -> String {
        use std::fmt::Write as _;
        let mut output = String::new();
        for &kind in kinds {
            write!(output, "{kind}:").unwrap();
            if let Some(bucket) = self.0.get(kind) {
                if let Some((n, align)) = bucket.last_miss {
                    write!(output, "{n},{align}").unwrap();
                } else {
                    output.push('-');
                }
                for room in &bucket.rooms {
                    write!(output, ":{},{}", room.size, room.start).unwrap();
                }
            } else {
                output.push('-');
            }
            output.push(';');
        }
        if output.is_empty() { output.push('_'); }
        output
    }
}
"""

CALL = """        let at = if bytes || section.size == 0 {
            area.take(section.size, section.align)?
        } else {
            own.settle(kinds, (section.size, section.align), area, reused)?
        };"""

# `settle` uses an old place exactly if it leaves the end of the segment as it was: no size is zero there.
OBSERVED = """        let skipped = bytes || section.size == 0;
        let before_cursor = (area.next(), area.end());
        let before = if skipped { "_".to_string() } else { own.verification_rooms(kinds) };
        let result = if skipped {
            area.take(section.size, section.align)
        } else {
            own.settle(kinds, (section.size, section.align), area, reused)
        };
        let after = if skipped { "_".to_string() } else { own.verification_rooms(kinds) };
        let again = !skipped && result.is_ok() && area.next() == before_cursor.0;
        eprintln!("BALD_ROOM {} {} {} {} {} {} {} {} {} {} {}", section.size, section.align,
            u8::from(bytes), before_cursor.0, before_cursor.1, before, u8::from(again),
            result.as_ref().map_or_else(|_| "-".to_string(), |addr| addr.to_string()),
            area.next(), area.end(), after);
        let at = result?;"""


PIN = """
                {
                    use std::sync::atomic::{AtomicUsize, Ordering};
                    static COUNT: AtomicUsize = AtomicUsize::new(0);
                    let id = COUNT.fetch_add(1, Ordering::Relaxed);
                    std::fs::write(format!("obs-pin-{id}"), object.elf.data).unwrap();
                    let claims = pinned_in[i].iter().map(|(v,p)| {
                        format!("{v},{},{},{}", p.address, p.room, u8::from(p.shared))
                    }).collect::<Vec<_>>().join(" ");
                    eprintln!("BALD_PIN {id} {i} {base} {} {} {claims}", section.size, section.align);
                }"""


def instrument(crate: str, source: str) -> str:
    if crate == "bald-elf-replace-spans" and source.count("pub struct Own(") == 1:
        return source + ACCESSOR
    if crate == "bald-elf-replace-plan" and source.count(CALL) == 1:
        source = source.replace(CALL, OBSERVED)
        for route, anchor, address in (
            ("folded", "if let Some(&at) = old.folded.get(&i).filter(|_| !unfolded(i)) {", "at"),
            ("held", "if let Some(at) = relaid.or(was.filter(|&at| arrayed || object.ordered(i) || named || held(at))) {", "at"),
            ("shared", "if consistent && !unfolded(i) && section.kind != SHT_NOBITS {", "base"),
            ("pin", "if !shared && let Some(base) = stays().filter(protected) {", "base"),
        ):
            if source.count(anchor) != 1:
                raise ValueError(f"unexpected {route} decision in {crate}")
            report = (f'\n                eprintln!("BALD_PLACE {route} {{}} {{}} {{}}", '
                      f'String::from_utf8_lossy(object.section_name(i)), {address}, object.elf.sections[i].size);')
            source = source.replace(anchor, anchor + report + (PIN if route == "pin" else ""))
        return source
    raise ValueError(f"unexpected allocator source in {crate}")


def check(rows: list[str]) -> int:
    """Check all recorded calls, including those inside attempts later abandoned."""
    events = [line.strip() for line in rows if line.startswith("BALD_ROOM ")]
    subprocess.run(
        ["lean", "-DwarningAsError=true", "--run", HERE / "LinkRoomsReplay.lean"],
        input="\n".join(events) + "\n", text=True, check=True,
    )
    return len(events)
