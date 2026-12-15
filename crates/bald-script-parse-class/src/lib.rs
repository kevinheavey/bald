//! Section-class declarations use the ordinary selector grammar, including KEEP.
use bald_script_parse_expr::ExprParser;
use bald_script_parse_state::{Parser, Result};
pub fn parse(parser: &mut Parser<'_>) -> Result<()> {
    parser.expect("(")?;
    let name = parser.symbol_name()?;
    parser.expect(")")?;
    if parser.st.classes.contains_key(&name) {
        return Err(format!("section class '{name}' already defined").into());
    }
    parser.expect("{")?;
    let mut inputs = Vec::new();
    while !parser.eat("}") {
        let position = parser.pos;
        if parser.unquoted_word_is("CLASS") {
            return Err(format!("section class '{name}' references another class").into());
        }
        parser.pos = position;
        let spec = if parser.unquoted_word_is("KEEP") {
            parser.keep_input()?
        } else {
            parser.pos = position;
            parser.input_item_for(true)?
        };
        inputs.push(spec);
    }
    parser.st.classes.insert(name, bald_script_class_state::Class::new(inputs));
    Ok(())
}
