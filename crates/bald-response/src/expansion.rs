// Share the traversal with the bounded proof storage. Separate invocations
// preserve distinct panic locations for token slicing and frame resumption.
macro_rules! response_expansion {
    (tokens) => {
        /// Expanded arguments, excluding argv[0].
        pub fn iter(&self) -> impl ExactSizeIterator<Item = &str> {
            self.expanded.iter().map(|&span| self.text(span))
        }

        fn text(&self, span: Span) -> &str {
            match span.source {
                Source::Buffer(buffer) => &self.buffers[buffer][span.start..span.end],
                Source::Decoded => {
                    // SAFETY: each decoded token is validated before its span is
                    // recorded, and spans never cross token boundaries.
                    unsafe { std::str::from_utf8_unchecked(&self.decoded[span.start..span.end]) }
                }
            }
        }
    };
    (files) => {
        /// Response expansion precedes option interpretation, including values and
        /// tokens after `--`. Unreadable `@` spellings remain ordinary arguments.
        /// An explicit stack keeps a 2000-deep chain off the call stack.
        fn expand_all(&mut self, spans: Vec<Span>, response_depth: usize) -> Result<()> {
            let spans = self.escape_nested(spans, response_depth);
            // No response token: reuse the owned argument array.
            if self.expanded.is_empty() && !spans.iter().any(|&span| self.text(span).starts_with('@')) {
                self.expanded = spans;
                return Ok(());
            }
            let mut stack = vec![(spans, 0, response_depth)];
            while let Some((spans, start, depth)) = stack.pop() {
                // Copy ordinary runs together, with one capacity check per run.
                let rest = &spans[start..];
                let Some(index) = rest.iter().position(|&span| self.text(span).starts_with('@')) else {
                    self.expanded.extend_from_slice(rest);
                    continue;
                };
                self.expanded.extend_from_slice(&rest[..index]);
                let native = self.native_argv;
                let child = self.expand_response(rest[index], depth)?;
                stack.push((spans, start + index + 1, depth));
                if !native && self.native_argv {
                    for (pending, start, _) in &mut stack {
                        self.escape(&mut pending[*start..]);
                    }
                }
                stack.extend(child.map(|(spans, depth)| (spans, 0, depth)));
            }
            Ok(())
        }

        /// Words read as plain text, argv's too, before a native response file.
        fn escape(&mut self, spans: &mut [Span]) {
            for span in spans {
                if let Some(text) = bald_native_argv::escape_response(self.text(*span)) {
                    *span = self.push_joined(&[text])[0];
                }
            }
        }

        fn escape_nested(&mut self, mut spans: Vec<Span>, response_depth: usize) -> Vec<Span> {
            if self.native_argv && response_depth != 0 {
                self.escape(&mut spans);
            }
            spans
        }
    };
}
