use super::*;

const PROVIDER: &str = r#"
pub mod values {
    #[derive(Clone)]
    pub struct Plain(pub u32);
    #[derive(Clone)]
    pub struct Other(pub u32);
    // Copy on its own is no evidence of the default clone_from.
    #[derive(Copy)]
    pub struct Special(pub u32, pub u32);
    impl Clone for Special {
        fn clone(&self)->Self{*self}
        fn clone_from(&mut self,src:&Self){self.0=src.0;self.1+=1;}
    }
}
"#;

const CONSUMER: &str = r#"
use provided::values::{Plain,Other,Special};
pub struct Both<X,Y>(X,Y);
impl<X: Clone, Y: Clone> Clone for Both<X,Y>{
    fn clone(&self)->Self{Self(self.0.clone(),self.1.clone())}
    fn clone_from(&mut self,src:&Self){
        self.0.clone_from(&src.0);
        self.1=src.1.clone();
    }
}
pub fn run()->(u32,u32,u32,u32) {
    let mut a=Both(Plain(1),Other(2));
    a.clone_from(&Both(Plain(23),Other(4)));
    let mut b=Both(Special(7,0),Other(2));
    b.clone_from(&Both(Special(17,5),Other(4)));
    ((a.0).0,(a.1).0,(b.0).0,(b.0).1)
}
#[cfg(test)]
#[test]
fn nested(){
    #[track_caller]
    fn checkpoint(){}
    checkpoint();
}
"#;

const DRIVER: &str = r#"
fn main(){
    let (a,b,c,d)=using_both::run();
    assert_eq!(a,23);
    assert_eq!(b,4);
    assert_eq!(c,17);
    assert_eq!(d,1);
    println!("{a} {b} {c} {d}");
}
"#;

fn check(root: &Path, real: bool) -> Result<()> {
    let dir = tempfile::tempdir()?;
    let order = vec![String::from("provided"), String::from("using_both")];
    let provider = fixture(&dir.path().join(&order[0]), PROVIDER)?;
    let mut consumer = fixture(&dir.path().join(&order[1]), CONSUMER)?;
    consumer.deps.insert(order[0].clone());
    let graph = Graph::from([(order[0].clone(), provider), (order[1].clone(), consumer)]);
    let r = Resolver::for_translation(&graph, &order)?;
    let mut labels = BTreeMap::new();
    for name in &order {
        let (label, changes) = emit::generate(root, name, &graph[name], &labels, &r)?;
        let report = changes.iter().find(|v| v["rule"] == "resolved method forwarding").context("missing dispatch")?;
        let src = fs::read_to_string(root.join(label.trim_start_matches("//")).join("src/lib.rs"))?;
        if name == &order[0] {
            assert!(src.contains("impl ::rt_dispatch::ForwardClone for Plain {}"));
            assert!(!src.contains("ForwardClone for Other"));
            assert_eq!(src.matches("ForwardClone for Special").count(), 1);
            assert_eq!(report["files"][0]["default_clones"].as_array().unwrap().len(), 1);
        } else {
            // The call expression and its callee path are separate HIR
            // references. Both belong to the test-only body.
            assert_eq!(report["tracked_references"], 2);
            assert_eq!(
                src.lines().position(|s| s.contains("checkpoint();")),
                CONSUMER.lines().position(|s| s.contains("checkpoint();"))
            );
        }
        labels.insert(name.clone(), label);
    }
    if real {
        let main = dir.path().join("main.rs");
        fs::write(&main, DRIVER)?;
        let units = order.iter().map(|n| (n.clone(), &graph[n], labels[n].as_str())).collect::<Vec<_>>();
        crate::compare::run_units(root, &units, &main, Default::default(), dir.path(), &r)?;
    }
    Ok(())
}

#[test]
fn demand_is_specific_to_the_resolved_type_and_parameter() -> Result<()> {
    check(tempfile::tempdir()?.path(), false)
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn execute_default_and_override_together() -> Result<()> {
    check(&crate::staging::workspace()?.0, true)
}
