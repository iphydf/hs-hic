#!/usr/bin/env bash
# Runs hic-check and compares its reports with the known ones.
#
# usage: hic-test.sh HIC_CHECK KNOWN CALLERS LIBRARIES SOURCES
#
# KNOWN has one report per line, without line numbers. The others are files with
# one path per line. hic checks the LIBRARIES and SOURCES together, but reports
# in the LIBRARIES don't count. Other code may call every name in the CALLERS.
set -eu

hic=$1 known=$2 callers=$3 libraries=$4 sources=$5
log=$TEST_TMPDIR/hic.log

# A name in a comment or a string isn't a call.
uncommented='"(\\.|[^"\\\n])*"|'"'(\\\\.|[^'\\\\])'"'|/[*]([^*]|[*]+[^*/])*[*]+/|//[^\n]*'
xargs cat <"$callers" | sed -zE "s@$uncommented@ @g" | grep -oE '[A-Za-z_][A-Za-z0-9_]*' | LC_ALL=C sort -u >"$TEST_TMPDIR/outside"

status=0
# hic needs absolute paths to find included files. It reads headers first.
{ grep -h '\.h$' "$libraries" "$sources"; grep -h '\.c$' "$libraries" "$sources"; } | sed "s|^|$PWD/|" >"$TEST_TMPDIR/files"
xargs "$hic" --max-errors 100000 --called-outside "$TEST_TMPDIR/outside" <"$TEST_TMPDIR/files" >"$log" 2>&1 || status=$?

# Without this line, hic stopped early and has no reports for another reason.
if ! grep -qE '^ *Refined check (successful|failed)\.$' "$log"; then
  echo "hic did not finish (exit code $status):"
  tail -n 40 "$log"
  exit 1
fi

sed 's/$/:/' "$libraries" >"$TEST_TMPDIR/libraries"
sed "s|^$PWD/||" "$log" | grep -E '^[^ ]+\.[ch]:[0-9]+: ' | grep -vFf "$TEST_TMPDIR/libraries" >"$TEST_TMPDIR/reports" || true
sed -E -e 's/^([^ ]+):[0-9]+: /\1: /' -e 's/, line [0-9]+\)/)/g' "$TEST_TMPDIR/reports" >"$TEST_TMPDIR/unnumbered"
LC_ALL=C sort "$TEST_TMPDIR/unnumbered" >"$TEST_TMPDIR/found"
LC_ALL=C sort "$known" >"$TEST_TMPDIR/known"
if [ -n "${TEST_UNDECLARED_OUTPUTS_DIR:-}" ]; then
  cp "$log" "$TEST_UNDECLARED_OUTPUTS_DIR/hic.log"
  cp "$TEST_TMPDIR/found" "$TEST_UNDECLARED_OUTPUTS_DIR/$(basename "$known")"
fi

LC_ALL=C comm -13 "$TEST_TMPDIR/known" "$TEST_TMPDIR/found" >"$TEST_TMPDIR/new"
LC_ALL=C comm -23 "$TEST_TMPDIR/known" "$TEST_TMPDIR/found" >"$TEST_TMPDIR/gone"

if [ -s "$TEST_TMPDIR/new" ]; then
  echo "$(wc -l <"$TEST_TMPDIR/new") new reports. These lines have them (at most 50 are shown):"
  paste "$TEST_TMPDIR/unnumbered" "$TEST_TMPDIR/reports" |
    awk -F'\t' 'NR == FNR { new[$1]; next } $1 in new { print $2 }' "$TEST_TMPDIR/new" - | head -n 50
fi
if [ -s "$TEST_TMPDIR/gone" ]; then
  echo "Reports that are gone. Remove them from $known:"
  cat "$TEST_TMPDIR/gone"
fi
if [ -s "$TEST_TMPDIR/new" ] || [ -s "$TEST_TMPDIR/gone" ]; then
  echo "The test outputs have hic's log and a new $(basename "$known")."
fi
[ ! -s "$TEST_TMPDIR/new" ] && [ ! -s "$TEST_TMPDIR/gone" ]
