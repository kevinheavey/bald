public protocol Greeting {
    associatedtype Subject
    func greet(_ subject: Subject) -> String
}

open class Greeter: Greeting {
    public var greeted = 0
    public init() {}
    open func word() -> String { "hello" }
    open func greet(_ subject: String) -> String {
        greeted += 1
        return "\(word()) \(subject) \(greeted)"
    }
}

public struct Record: Hashable {
    public var id: Int
    public var note: String
    public init(id: Int, note: String) { (self.id, self.note) = (id, note) }
}

public func longest<C: Collection>(_ items: C) -> C.Element? where C.Element: Collection {
    items.max { $0.count < $1.count }
}

@inlinable public func twice<T>(_ value: T, _ change: (T) -> T) -> T { change(change(value)) }
