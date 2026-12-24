//! Where a script's own alignments let an output section's contents drift.
//!
//! Addresses in a section keep their distance as long as its padding does. A
//! script can align the location counter inside a section to more than the
//! section itself is (`. = ALIGN(16);` in one aligned to 4): that padding
//! depends on where the section starts, which moves as code shrinks.
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR};
use bald_layout_merge_types::OutputSection;
use bald_script_expr::Expr::{self, Addr, Align, Dot, LoadAddr, SizeOf, Sym};
use bald_script_operators::BinOp;
use bald_script_sections::{Command, SecCommand, Sections};

/// The alignments a script asks for between contents of one section, beyond
/// the section's own.
#[derive(Default)]
pub struct Realigned {
    alignments: Vec<u64>,
    /// How far past the location counter `__global_pointer$` is set here.
    gp_bias: Option<u64>,
    /// The largest alignment between the section and a `__global_pointer$`
    /// set outside it: the one can move by less than this more or less than
    /// the other.
    outside: u64,
}

impl Realigned {
    /// The same for the section that `__global_pointer$` goes by.
    pub(crate) fn around_gp(
        script: Option<&Sections>,
        outsecs: &[OutputSection],
        owner: &OutputSection,
        gp: u64,
    ) -> Self {
        let outside = script.zip(owner.script_id()).map_or(0, |(script, id)| {
            let commands = script.commands();
            let command = id.lookup(commands);
            let owner_at = commands.iter().position(|other| std::ptr::eq(other, command));
            owner_at.map_or(0, |owner_at| outside(script, outsecs, owner, owner_at, gp))
        });
        Self { outside, ..Self::of(script, owner) }
    }

    pub fn of(script: Option<&Sections>, section: &OutputSection) -> Self {
        let mut found = Self::default();
        let (Some(script), Some(command)) = (script, section.script_id()) else { return found };
        let Command::Output(output) = command.lookup(script.commands()) else { return found };
        let start = start_align(output, section.align);
        found.alignments.extend((start < section.align).then_some(section.align));
        let (mut pending, mut started) = (Vec::new(), false);
        for command in &output.body {
            match command {
                SecCommand::Assign(assign) if assign.name == "__global_pointer$" => {
                    alignments(&assign.expr, &mut pending);
                    found.gp_bias = if let Expr::Dot = &assign.expr {
                        Some(0)
                    } else if let Expr::Bin(BinOp::Add, dot, bias) = &assign.expr
                        && let (Expr::Dot, Expr::Num(bias)) = (&**dot, &**bias)
                    {
                        Some(*bias)
                    } else {
                        None
                    };
                }
                SecCommand::Assign(assign) => {
                    // What comes before any contents moves them all alike.
                    if started && assign.is_dot() {
                        alignments(&assign.expr, &mut pending);
                    }
                    continue;
                }
                SecCommand::Input(_) | SecCommand::Data(_) => {}
                SecCommand::Fill(_) => continue,
            }
            started = true;
            found.alignments.extend(pending.drain(..).filter(|&align| align > start));
        }
        found
    }

    /// By how much the distance between `gp` and `addr` can change: by less
    /// than the largest alignment with a boundary between `addr` and the
    /// place `gp` was set at.
    #[inline]
    pub fn margin(&self, gp: u64, addr: u64) -> u64 {
        if self.alignments.is_empty() { self.outside } else { self.crossed(gp, addr).max(self.outside) }
    }

    #[cold]
    fn crossed(&self, gp: u64, addr: u64) -> u64 {
        let crosses = |align: u64| {
            self.gp_bias.is_none_or(|bias| {
                let place = gp.wrapping_sub(bias);
                place.min(addr) / align != place.max(addr) / align
            })
        };
        self.alignments.iter().copied().filter(|&align| crosses(align)).max().unwrap_or(0)
    }

    pub fn largest(&self) -> u64 {
        self.alignments.iter().copied().max().unwrap_or(0)
    }
}

/// See `Realigned::outside`. `PINNED_SLACK`, more than gp reaches, where the
/// two need not move together at all.
fn outside(script: &Sections, outsecs: &[OutputSection], owner: &OutputSection, owner_at: usize, gp: u64) -> u64 {
    let commands = script.commands();
    let placed = placed(commands, outsecs);
    let mut sources = Sources { commands, placed: &placed, found: Vec::new(), alignments: Vec::new() };
    sources.symbol(b"__global_pointer$", 0, 0);
    let mut largest = sources.alignments.iter().copied().max().unwrap_or(0);
    let distance = |&(_, low, high): &(usize, u64, u64)| low.saturating_sub(gp).max(gp.saturating_sub(high));
    let nearest = sources.found.iter().map(distance).min();
    for source in &sources.found {
        let align = between(script, &placed, owner_at, source.0);
        // Of several places, one too far to take over from the nearest as
        // they drift does not matter.
        let near = distance(source);
        if Some(near) == nearest || near <= align.max(largest).saturating_mul(2) {
            largest = largest.max(align);
        }
    }
    // Sections the script does not name may have been put between the two.
    let orphan = |s: &&OutputSection| orphan(s) && s.addr.abs_diff(owner.addr) < 4096;
    if sources.found.iter().all(|&(at, ..)| at == owner_at) {
        return largest;
    }
    outsecs.iter().filter(orphan).map(|s| s.align).filter(|&align| align > 1).max().unwrap_or(0).max(largest)
}

/// Each command's output section.
fn placed<'a>(commands: &[Command], outsecs: &'a [OutputSection]) -> Vec<Option<&'a OutputSection>> {
    let mut placed = vec![None; commands.len()];
    for section in outsecs {
        if let Some(at) = position(commands, section) {
            placed[at] = Some(section);
        }
    }
    placed
}

fn position(commands: &[Command], section: &OutputSection) -> Option<usize> {
    let command = section.script_id()?.lookup(commands);
    commands.iter().position(|other| std::ptr::eq(other, command))
}

/// If an expression only advances the location counter by a constant or up to a
/// boundary of at most a page, so that what comes after moves with what comes
/// before: the largest boundary, or 1.
fn advances(expr: &Expr) -> Option<u64> {
    let mut found = vec![1];
    alignments(expr, &mut found);
    let other = |e: &Expr| {
        !matches!(e, Expr::Dot | Expr::Num(_) | Expr::Align(None, _) | Expr::Bin(BinOp::Add | BinOp::And, ..))
    };
    let largest = found.into_iter().max()?;
    let moves = expr.any(&|e| matches!(e, Expr::Dot | Expr::Align(None, _)));
    (moves && !expr.any(&other) && largest <= super::PINNED_SLACK).then_some(largest)
}

/// `advances` for all that an output section's body does to the location counter.
fn inner(output: &bald_script_sections::OutputSection) -> Option<u64> {
    output.body.iter().try_fold(1, |largest, command| match command {
        SecCommand::Assign(assign) if assign.is_dot() => Some(advances(&assign.expr)?.max(largest)),
        SecCommand::Assign(_) | SecCommand::Input(_) | SecCommand::Data(_) | SecCommand::Fill(_) => Some(largest),
    })
}

/// What a pinned link holds back within an output section, beyond its alignment.
pub(crate) fn slack(script: Option<&Sections>, section: &OutputSection) -> u64 {
    match script.zip(section.script_id()).map(|(script, id)| id.lookup(script.commands())) {
        Some(Command::Output(output)) => inner(output).unwrap_or(super::PINNED_SLACK),
        _ => 1,
    }
}

/// What the start of an output section aligned to `own` stays a multiple of as
/// code before it shrinks. GNU ld takes an address in a script as it is, so
/// after `.data . :` the padding inside moves too. A constant address stays.
fn start_align(output: &bald_script_sections::OutputSection, own: u64) -> u64 {
    let Some(address) = &output.addr else { return own };
    if let Expr::Align(None, align) = address
        && let Expr::Num(align) = &**align
    {
        return own.min(align & align.wrapping_neg());
    }
    let moves = |e: &Expr| matches!(e, Dot | Align(None, _) | Sym(_) | Addr(_) | LoadAddr(_) | SizeOf(_));
    if address.any(&moves) { 1 } else { own }
}

/// The memory region that a script names for an output section, by its own name.
fn region<'a>(script: &'a Sections, output: &'a bald_script_sections::OutputSection) -> Option<&'a [u8]> {
    output.region.as_deref().map(|name| script.region_of(name))
}

/// Whether a loaded section is one that the script does not name.
fn orphan(section: &OutputSection) -> bool {
    section.script_id().is_none() && section.flags & SHF_ALLOC != 0
}

/// Which output sections a script puts one right after the other (firmware's
/// `.data` and `.bss` in one memory region), so that they move together but
/// for alignments between them: those with the same number, `NONE` for none.
pub(crate) fn chains(script: &Sections, outsecs: &[OutputSection]) -> Vec<u32> {
    let commands = script.commands();
    let placed = placed(commands, outsecs);
    let mut chains = vec![super::NONE; outsecs.len()];
    // What the script does not name can have been put anywhere.
    let small = |s: &OutputSection| s.align <= super::PINNED_SLACK;
    if !outsecs.iter().filter(|s| orphan(s)).all(small) {
        return chains;
    }
    // Each memory region has a location counter of its own, so firmware's
    // `.tdata` in flash does not part `.data` from `.bss`.
    let mut regions: Vec<(Option<&[u8]>, u32)> = Vec::new();
    let (mut chain, mut current) = (0, None::<usize>);
    for (command, section) in commands.iter().zip(&placed) {
        match command {
            Command::Assign(assign) if assign.is_dot() => {
                if let Some(at) = current.filter(|_| advances(&assign.expr).is_none()) {
                    chain += 1;
                    regions[at].1 = chain;
                }
            }
            Command::Output(output) => {
                let region = region(script, output);
                let allocated = section.is_some_and(|section| section.flags & SHF_ALLOC != 0);
                if region.is_none() && allocated && !script.regions().is_empty() {
                    // Its attributes choose any of them.
                    for (_, number) in &mut regions {
                        chain += 1;
                        *number = chain;
                    }
                }
                let known = regions.iter().position(|(other, _)| *other == region);
                let at = known.unwrap_or(regions.len());
                let follows = known.is_some()
                    && (region.is_some() || script.regions().is_empty())
                    && output.overlay.is_none()
                    && !output.nonalloc
                    && !output.has_fixed_addr()
                    && output.addr.as_ref().is_none_or(|addr| advances(addr).is_some())
                    && section.is_none_or(small);
                if known.is_none() {
                    regions.push((region, 0));
                }
                if !follows {
                    chain += 1;
                    regions[at].1 = chain;
                }
                if let Some(placed) = section.and_then(|section| outsecs.iter().position(|s| std::ptr::eq(s, section)))
                {
                    chains[placed] = regions[at].1;
                }
                if inner(output).is_none() {
                    chain += 1;
                    regions[at].1 = chain;
                }
                current = Some(at);
            }
            Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => {}
        }
    }
    chains
}

/// See `Drift::follows`: of two sections in one chain.
pub(crate) fn follows(
    script: &Sections,
    outsecs: &[OutputSection],
    a: &OutputSection,
    b: &OutputSection,
) -> Option<u64> {
    let commands = script.commands();
    let (a, b) = if a.addr <= b.addr { (a, b) } else { (b, a) };
    let (first, last) = (position(commands, a)?, position(commands, b)?);
    if first > last {
        return None;
    }
    let orphans = outsecs.iter().filter(|s| orphan(s) && s.addr >= a.addr && s.addr <= b.addr);
    let align = between(script, &placed(commands, outsecs), first, last);
    let align = orphans.map(|s| s.align).max().unwrap_or(0).max(align);
    // Both start on what the first one's start is a multiple of before and after,
    // unless gp is set behind code, which shrinks by any number of instructions.
    let code = |s: &OutputSection| s.flags & (SHF_ALLOC | SHF_EXECINSTR) == SHF_ALLOC | SHF_EXECINSTR && s.size != 0;
    let code = outsecs.iter().any(|s| code(s) && s.addr >= a.addr && s.addr < b.addr);
    let start = commands[first].output().filter(|_| !code).map_or(1, |output| start_align(output, a.align));
    Some(if align > start { align } else { 0 })
}

/// The largest alignment between the contents of the script's `owner_at`th
/// command, an output section, and a place in or at its `set_at`th.
fn between(script: &Sections, placed: &[Option<&OutputSection>], owner_at: usize, set_at: usize) -> u64 {
    if owner_at == set_at {
        return 0;
    }
    let (first, last) = (owner_at.min(set_at), owner_at.max(set_at));
    let mut found = Vec::new();
    // The first section's memory region, and whether the location counter is in another.
    let (mut home, mut away) = (None, false);
    for (at, (command, placed)) in script.commands().iter().zip(placed).enumerate().take(last + 1).skip(first) {
        match command {
            Command::Assign(assign) if assign.is_dot() => {
                if !assign.expr.any(&|e| matches!(e, Expr::Dot | Expr::Align(None, _))) {
                    return super::PINNED_SLACK;
                }
                alignments(&assign.expr, &mut found);
            }
            Command::Output(output) => {
                let region = region(script, output);
                away = *home.get_or_insert(region) != region;
                if away && region.is_some() {
                    continue;
                }
                let own = placed.map_or(1, |section| section.align);
                if at > first {
                    if output.has_fixed_addr() || away {
                        return super::PINNED_SLACK;
                    }
                    if let Some(addr) = &output.addr {
                        alignments(addr, &mut found);
                    }
                    found.push(own);
                }
                if at == owner_at && at == last {
                    continue;
                }
                let start = start_align(output, own);
                let mut inner = vec![own];
                for command in &output.body {
                    if let SecCommand::Assign(assign) = command
                        && assign.is_dot()
                    {
                        alignments(&assign.expr, &mut inner);
                    }
                }
                found.extend(inner.into_iter().filter(|&align| align > start));
            }
            Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => {}
        }
    }
    if away {
        return super::PINNED_SLACK;
    }
    found.into_iter().filter(|&align| align > 1).max().unwrap_or(0)
}

/// The places an expression takes its value from.
struct Sources<'a> {
    commands: &'a [Command],
    placed: &'a [Option<&'a OutputSection>],
    /// The command each is in or at, and between which values it gives.
    found: Vec<(usize, u64, u64)>,
    alignments: Vec<u64>,
}

impl Sources<'_> {
    /// What `name` plus `bias` goes by. `depth` bounds symbols set from each
    /// other.
    fn symbol(&mut self, name: &[u8], bias: u64, depth: u32) {
        if depth == 8 {
            return;
        }
        for (at, command) in self.commands.iter().enumerate() {
            match command {
                Command::Assign(assign) if assign.name.as_bytes() == name => {
                    self.expression(&assign.expr, at, bias, depth);
                }
                Command::Output(output) => {
                    for command in &output.body {
                        if let SecCommand::Assign(assign) = command
                            && assign.name.as_bytes() == name
                        {
                            self.expression(&assign.expr, at, bias, depth);
                        }
                    }
                }
                Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => {}
            }
        }
    }

    #[expect(clippy::wildcard_enum_match_arm)]
    fn expression(&mut self, expr: &Expr, at: usize, bias: u64, depth: u32) {
        match expr {
            Expr::Dot => self.place(at, bias),
            Expr::Align(None, _) => {
                alignments(expr, &mut self.alignments);
                self.place(at, bias);
            }
            Expr::Sym(name) => self.symbol(name, bias, depth + 1),
            Expr::Addr(name) => {
                let named = |command: &Command| matches!(command, Command::Output(o) if o.name == *name);
                if let Some(at) = self.commands.iter().position(named)
                    && let Some(section) = self.placed[at]
                {
                    let value = section.addr.wrapping_add(bias);
                    self.found.push((at, value, value));
                }
            }
            Expr::Bin(BinOp::Add, value, offset) if let Expr::Num(offset) = &**offset => {
                self.expression(value, at, bias.wrapping_add(*offset), depth);
            }
            Expr::Bin(BinOp::Sub, value, offset) if let Expr::Num(offset) = &**offset => {
                self.expression(value, at, bias.wrapping_sub(*offset), depth);
            }
            _ => {
                alignments(expr, &mut self.alignments);
                expr.children().for_each(|child| self.expression(child, at, bias, depth));
            }
        }
    }

    /// The location counter in or at command `at`: between the end of what
    /// was placed before it and the start of what is after it.
    fn place(&mut self, at: usize, bias: u64) {
        let (low, high) = if let Some(section) = self.placed[at] {
            (section.addr, section.addr + section.size)
        } else {
            let before = self.placed[..at].iter().rev().find_map(|section| *section);
            let after = self.placed[at..].iter().find_map(|section| *section);
            let low = before.map(|section| section.addr + section.size).or(after.map(|section| section.addr));
            let Some(low) = low else { return };
            (low, after.map_or(low, |section| section.addr.max(low)))
        };
        self.found.push((at, low.wrapping_add(bias), high.wrapping_add(bias)));
    }
}

/// The alignments `expr` rounds to: `ALIGN(n)`, `& ~(n - 1)` and `% n`.
fn alignments(expr: &Expr, out: &mut Vec<u64>) {
    let number = |expr: &Expr| if let Expr::Num(n) = expr { Some(*n) } else { None };
    #[expect(clippy::wildcard_enum_match_arm)]
    let align = match expr {
        Expr::Align(_, align) => Some(number(align).unwrap_or(super::PINNED_SLACK)),
        Expr::Bin(BinOp::And, a, b) => number(b).or_else(|| number(a)).map(u64::wrapping_neg),
        Expr::Bin(BinOp::Mod, _, n) => number(n),
        _ => None,
    };
    out.extend(align.filter(|&align| align > 1));
    expr.children().for_each(|child| alignments(child, out));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_boundaries_between_gp_and_the_address_count() {
        let realigned = Realigned { alignments: vec![16, 4096], gp_bias: Some(0x800), outside: 0 };
        let gp = 0x12000 + 0x800;
        assert_eq!(realigned.margin(gp, 0x1200c), 0);
        assert_eq!(realigned.margin(gp, 0x12010), 16);
        assert_eq!(realigned.margin(gp, 0x12fff), 16);
        assert_eq!(realigned.margin(gp, 0x13000), 4096);
        // Not told where gp was set: any boundary may be between.
        let realigned = Realigned { gp_bias: None, ..realigned };
        assert_eq!(realigned.margin(gp, 0x1200c), 4096);
        assert_eq!(Realigned::default().margin(gp, 0x13000), 0);
        let realigned = Realigned { outside: 64, ..Realigned::default() };
        assert_eq!(realigned.margin(gp, gp), 64);
    }

    #[test]
    fn alignments_are_found_in_each_spelling() {
        let found = |expr: &Expr| {
            let mut out = Vec::new();
            alignments(expr, &mut out);
            out
        };
        let dot = || Box::new(Expr::Dot);
        let bin = |op, a, b| Expr::Bin(op, a, Box::new(b));
        assert_eq!(found(&Expr::Align(None, Box::new(Expr::Num(64)))), [64]);
        assert_eq!(found(&Expr::Align(Some(dot()), dot())), [super::super::PINNED_SLACK]);
        let up = bin(BinOp::Add, dot(), Expr::Num(15));
        assert_eq!(found(&bin(BinOp::And, Box::new(up), Expr::Num(!15))), [16]);
        assert_eq!(found(&bin(BinOp::Mod, dot(), Expr::Num(8))), [8]);
        assert_eq!(found(&bin(BinOp::Add, dot(), Expr::Num(8))), []);
    }
}
