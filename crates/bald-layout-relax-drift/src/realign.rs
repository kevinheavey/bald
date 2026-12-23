//! Where a script's own alignments let an output section's contents drift.
//!
//! Addresses in a section keep their distance as long as its padding does. A
//! script can align the location counter inside a section to more than the
//! section itself is (`. = ALIGN(16);` in one aligned to 4): that padding
//! depends on where the section starts, which moves as code shrinks.
use bald_layout_merge_types::OutputSection;
use bald_script_expr::Expr;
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
            found.alignments.extend(pending.drain(..).filter(|&align| align > section.align));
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
    let mut placed = vec![None; commands.len()];
    for section in outsecs {
        if let Some(command) = section.script_id().map(|id| id.lookup(commands))
            && let Some(at) = commands.iter().position(|other| std::ptr::eq(other, command))
        {
            placed[at] = Some(section);
        }
    }
    let mut sources = Sources { commands, placed: &placed, found: Vec::new(), alignments: Vec::new() };
    sources.symbol(b"__global_pointer$", 0, 0);
    let mut largest = sources.alignments.iter().copied().max().unwrap_or(0);
    let distance = |&(_, low, high): &(usize, u64, u64)| low.saturating_sub(gp).max(gp.saturating_sub(high));
    let nearest = sources.found.iter().map(distance).min();
    for source in &sources.found {
        let align = between(commands, &placed, owner_at, source.0);
        // Of several places, one too far to take over from the nearest as
        // they drift does not matter.
        let near = distance(source);
        if Some(near) == nearest || near <= align.max(largest).saturating_mul(2) {
            largest = largest.max(align);
        }
    }
    // Sections the script does not name may have been put between the two.
    let orphan = |s: &&OutputSection| {
        s.script_id().is_none() && s.flags & bald_elf_types::SHF_ALLOC != 0 && s.addr.abs_diff(owner.addr) < 4096
    };
    if sources.found.iter().all(|&(at, ..)| at == owner_at) {
        return largest;
    }
    outsecs.iter().filter(orphan).map(|s| s.align).filter(|&align| align > 1).max().unwrap_or(0).max(largest)
}

/// The largest alignment between the contents of the script's `owner_at`th
/// command, an output section, and a place in or at its `set_at`th.
fn between(commands: &[Command], placed: &[Option<&OutputSection>], owner_at: usize, set_at: usize) -> u64 {
    if owner_at == set_at {
        return 0;
    }
    let (first, last) = (owner_at.min(set_at), owner_at.max(set_at));
    let mut found = Vec::new();
    let mut previous: Option<&bald_script_sections::OutputSection> = None;
    for at in first..=last {
        match &commands[at] {
            Command::Assign(assign) if assign.is_dot() => {
                if !assign.expr.any(&|e| matches!(e, Expr::Dot | Expr::Align(None, _))) {
                    return super::PINNED_SLACK;
                }
                alignments(&assign.expr, &mut found);
            }
            Command::Output(output) => {
                let own = placed[at].map_or(1, |section| section.align);
                if at > first {
                    if output.addr.is_some() || previous.is_some_and(|before| before.region != output.region) {
                        return super::PINNED_SLACK;
                    }
                    found.push(own);
                }
                previous = Some(output);
                if at == owner_at && at == last {
                    continue;
                }
                let mut inner = Vec::new();
                for command in &output.body {
                    if let SecCommand::Assign(assign) = command
                        && assign.is_dot()
                    {
                        alignments(&assign.expr, &mut inner);
                    }
                }
                found.extend(inner.into_iter().filter(|&align| align > own));
            }
            Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => {}
        }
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
