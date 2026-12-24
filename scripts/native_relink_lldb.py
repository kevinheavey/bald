"""Run inside LLDB by verify-native-relinks.py: step into each marked call and write down what LLDB says."""
import json
import os

import lldb


def describe(frame):
    entry = frame.GetLineEntry()
    name = frame.GetDisplayFunctionName() or frame.GetFunctionName() or "?"
    return f"{name.split('(')[0]} {entry.GetFileSpec().GetFilename() or ''}:{entry.GetLine()}"


def look(at, thread):
    frames = [describe(f) for f in thread if (f.GetModule().GetFileSpec().GetFilename() or "") in IMAGES]
    frame = thread.GetFrameAtIndex(0)
    variables = {v.GetName(): v.GetValue() or v.GetSummary() for v in frame.GetVariables(True, True, False, True)}
    # Pointers differ from run to run.
    plain = {n: v for n, v in variables.items() if v and not v.startswith("0x")}
    # On entry they hold what was in memory.
    return {"at": at, "frames": frames, "locals": {} if at.startswith("step") else plain, "reason": thread.GetStopReason()}


def session(debugger):
    debugger.SetAsync(False)
    target = debugger.CreateTarget(os.environ["RELINK_IMAGE"])
    stops = json.loads(os.environ["RELINK_STOPS"])
    for file, line, _ in stops:
        point = target.BreakpointCreateByLocation(file, line)
        # A call's line can also have an unwinding part.
        point.SetOneShot(True)
    seen = []
    error = lldb.SBError()
    process = target.Launch(debugger.GetListener(), [], None, None, "/dev/null", "/dev/null", os.getcwd(), 0, False, error)
    if error.Fail():
        return [{"at": f"launch failed: {error}", "frames": [], "locals": {}}]
    for _, _, name in stops:
        thread = process.GetSelectedThread()
        seen.append(look("stop", thread))
        debugger.HandleCommand("thread step-in")
        seen.append(look(f"step {name}", thread))
        debugger.HandleCommand("thread step-over")
        seen.append(look("next", thread))
        debugger.HandleCommand("thread step-out")
        seen.append(look("out", thread))
        process.Continue()
    # A breakpoint on a name must stop in the function itself, once. After a
    # patch moved it, LLDB also names the place in the jump, without a line.
    if process.IsValid():
        process.Kill()
    for _, _, name in stops:
        point = [p for p in target.BreakpointCreateByName(name) if p.GetAddress().GetLineEntry().GetLine()]
        for location in point:
            print(f"@@ place {name} {location.GetAddress().GetFunction().GetStartAddress().GetFileAddress():x}")
        places = [p.GetAddress().GetLineEntry() for p in point]
        seen.append({"at": f"name {name}", "frames": sorted(f"{p.GetFileSpec().GetFilename()}:{p.GetLine()}" for p in places),
                     "locals": {}})
    return seen


IMAGES = ("out", os.environ.get("RELINK_LIBRARY", ""))


def __lldb_init_module(debugger, _):
    seen = session(debugger)
    with open(os.environ["RELINK_RESULT"], "w") as result:
        json.dump(seen, result)
