
local t = {}
for i = 1, 20000 do t[i] = string.format("%05d:%s", i, string.rep("x", i % 17)) end
table.sort(t, function(a, b) return a > b end)
local h = 0
for _, v in ipairs(t) do h = (h * 31 + #v + v:byte(1)) % 1000000007 end
local co = coroutine.wrap(function() for i = 1, 100 do coroutine.yield(i * i) end end)
local s = 0; for _ = 1, 100 do s = s + co() end
local ok, err = pcall(function() error({code = 42}) end)
local m = 0; for k in string.gmatch("the quick brown fox jumps", "%a+") do m = m + #k end
local f = 1.0; for i = 1, 50 do f = f * 1.1 + math.sin(i) end
collectgarbage()
print(h, s, ok, err.code, m, string.format("%.6f", f), #utf8.char(72, 228, 8364, 128512), math.tointeger(2^53))
