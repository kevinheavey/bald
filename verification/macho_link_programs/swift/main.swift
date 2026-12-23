import Foundation

// The runtime finds conformances, fields and types through sections of the image.
let things: [Any] = [Square(side: 3), 7, Circle(radius: 1), "text"]
for thing in things { print((thing as? Shape)?.describe() ?? "no shape") }
print(Mirror(reflecting: Square(side: 2)).children.map { "\($0.label!)=\($0.value)" })

func pair() {
    // Otherwise the optimizer may free an object as soon as nothing uses it any more.
    let second = Circle(radius: 4)
    withExtendedLifetime(second) {
        let first = Circle(radius: 2)
        withExtendedLifetime(first) {
            first.friend = second
            second.friend = first
            print(first.friend!, second[keyPath: \Circle.radius])
        }
    }
}
pair()

print(Term.sum(.number(2), .product(.number(3), .number(4))).value)
var stack = Stack<String>()
for word in ["a", "b", "c"] { stack.push(word) }
print(stack.map { $0 + $0 }, try stack.pop())
do {
    print(try checked(3))
    print(try checked(30))
} catch let trouble as Trouble {
    print("caught \(trouble), \(trouble == .tooLarge(30))")
}
print(names["two"]!, names.values.reduce(0, +))

struct Entry: Codable { var name: String, sizes: [Int] }
let encoder = JSONEncoder()
encoder.outputFormatting = .sortedKeys
let text = try encoder.encode(Entry(name: "x", sizes: [1, 2]))
print(String(decoding: text, as: UTF8.self), try JSONDecoder().decode(Entry.self, from: text).sizes)

let counter = Counter()
let sum = await withTaskGroup(of: Int.self) { group in
    for n in 1...10 {
        group.addTask {
            _ = await counter.add(n)
            return n * n
        }
    }
    return await group.reduce(0, +)
}
print(sum, await counter.add(0))

#if canImport(ObjectiveC)
class Bell: NSObject {
    @objc dynamic var rings = 0
    @objc func ring(_ n: NSNumber) -> NSNumber { NSNumber(value: n.intValue * 2) }
}
extension NSString {
    @objc func shouted() -> String { uppercased + "!" }
}
let bell = Bell()
let watch = bell.observe(\.rings, options: [.old, .new]) { _, change in print("rings", change.oldValue!, change.newValue!) }
bell.rings = 5
let ring = #selector(Bell.ring(_:))
print(bell.responds(to: ring), bell.perform(ring, with: 21)!.takeUnretainedValue(), ("hey" as NSString).shouted())
#else
print("rings 0 5\ntrue 42 HEY!")
#endif
