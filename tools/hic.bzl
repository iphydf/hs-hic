"""Checks a C program with hic as a test."""

def _optimised_impl(_settings, _attr):
    return {"//command_line_option:compilation_mode": "opt"}

# Without optimisation, hic takes many times longer.
_optimised = transition(
    implementation = _optimised_impl,
    inputs = [],
    outputs = ["//command_line_option:compilation_mode"],
)

def _path_list(ctx, name, files):
    out = ctx.actions.declare_file("%s.%s" % (ctx.label.name, name))
    ctx.actions.write(out, "".join([f.short_path + "\n" for f in files]))
    return out

def _hic_test_impl(ctx):
    hic = ctx.attr._hic[0][DefaultInfo]

    libraries = sorted(ctx.files.libraries, key = lambda f: f.short_path)
    sources = sorted(ctx.files.srcs, key = lambda f: f.short_path)
    checked = {f: True for f in libraries + sources}
    callers = [f for f in ctx.files.callers if f not in checked]

    sources_list = _path_list(ctx, "sources", sources)
    libraries_list = _path_list(ctx, "libraries", libraries)
    callers_list = _path_list(ctx, "callers", callers)

    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(
        output = exe,
        content = "#!/usr/bin/env bash\nexec %s\n" % " ".join([f.short_path for f in [
            ctx.executable._runner,
            hic.files_to_run.executable,
            ctx.file.known,
            callers_list,
            libraries_list,
            sources_list,
        ]]),
        is_executable = True,
    )

    runfiles = ctx.runfiles(files = sources + libraries + callers + [
        ctx.executable._runner,
        ctx.file.known,
        callers_list,
        libraries_list,
        sources_list,
    ])
    return [DefaultInfo(
        executable = exe,
        runfiles = runfiles.merge(hic.default_runfiles),
    )]

hic_test = rule(
    doc = "Fails if hic reports anything that isn't in the list of known reports, or no longer reports something in it.",
    implementation = _hic_test_impl,
    test = True,
    attrs = {
        "callers": attr.label_list(
            doc = "Code that hic doesn't check. It may call any function it names.",
            allow_files = True,
        ),
        "known": attr.label(
            doc = "The known reports, one per line, without line numbers.",
            allow_single_file = True,
            mandatory = True,
        ),
        "libraries": attr.label_list(
            doc = "C files that hic reads as part of the program. Reports in them don't count.",
            allow_files = [".c", ".h"],
        ),
        "srcs": attr.label_list(
            doc = "The C files hic checks together, as one program.",
            allow_files = [".c", ".h"],
        ),
        "_hic": attr.label(
            default = Label("//hs-hic/tools:hic-check"),
            executable = True,
            cfg = _optimised,
        ),
        "_runner": attr.label(
            default = Label("//hs-hic/tools:hic-test.sh"),
            allow_single_file = True,
            executable = True,
            cfg = "exec",
        ),
    },
)
