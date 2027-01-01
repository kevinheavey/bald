use codec as published;

fn options(driver: Driver, unchecked: Vec<String>) -> Invocation {
    Invocation { driver, unchecked }
}
