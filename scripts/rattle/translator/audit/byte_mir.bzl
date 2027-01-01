"""Request stock Rattle interface and MIR outputs, without proving or linking."""

load("//bazel:rules.bzl", "CrateInfo")

def _byte_mir(ctx):
    crate = ctx.attr.crate[CrateInfo]
    files = [crate.interface, crate.codegen_interface] + crate.mir.to_list()
    listing = ctx.actions.declare_file(ctx.label.name + ".json")
    ctx.actions.write(listing, json.encode([file.short_path for file in files]))
    return [DefaultInfo(files = depset([listing] + files))]

byte_mir = rule(
    implementation = _byte_mir,
    attrs = {"crate": attr.label(mandatory = True, providers = [CrateInfo])},
)
