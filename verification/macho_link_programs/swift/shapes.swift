protocol Shape {
    var area: Double { get }
    func describe() -> String
}

extension Shape {
    func describe() -> String { "\(type(of: self)) \(area)" }
}

struct Square: Shape {
    var side: Double
    var area: Double { side * side }
}

final class Circle: Shape, CustomStringConvertible {
    let radius: Double
    weak var friend: Circle?
    init(radius: Double) { self.radius = radius }
    deinit { print("free \(radius)") }
    var area: Double { 3 * radius * radius }
    var description: String { "circle of \(radius)" }
}

indirect enum Term {
    case number(Int)
    case sum(Term, Term)
    case product(Term, Term)

    var value: Int {
        switch self {
        case .number(let n): return n
        case .sum(let a, let b): return a.value + b.value
        case .product(let a, let b): return a.value * b.value
        }
    }
}

enum Trouble: Error, Equatable {
    case empty
    case tooLarge(Int)
}

struct Stack<Element>: Sequence {
    private var items: [Element] = []
    mutating func push(_ item: Element) { items.append(item) }
    mutating func pop() throws -> Element {
        guard let last = items.popLast() else { throw Trouble.empty }
        return last
    }
    func makeIterator() -> AnyIterator<Element> { AnyIterator(items.reversed().makeIterator()) }
}

func checked(_ n: Int) throws -> Int {
    defer { print("checked \(n)") }
    if n > 10 { throw Trouble.tooLarge(n) }
    return n
}

// Made on first use.
let names: [String: Int] = {
    print("fill names")
    return ["one": 1, "two": 2, "three": 3]
}()

actor Counter {
    private var total = 0
    func add(_ n: Int) -> Int {
        total += n
        return total
    }
}
