import Greeter

final class Loud: Greeter {
    override func word() -> String { super.word().uppercased() }
}

func welcome<G: Greeting>(_ greeter: G, _ subject: G.Subject) { print(greeter.greet(subject)) }

let loud = Loud()
welcome(loud, "world")
welcome(Greeter(), "you")
print(loud.greet("again"), (loud as Any) is any Greeting)
print(Set([Record(id: 1, note: "a"), Record(id: 1, note: "a"), Record(id: 2, note: "b")]).count)
print(longest([[1], [2, 3, 4], []])!, twice(3) { $0 * $0 })
