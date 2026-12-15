#!/bin/sh
# Clean build of the standalone session.  Run from this folder in the Cygwin terminal:  ./build.sh
# Then send back build_log.txt.
echo "== placeholder check (expect no output)"
grep -n "sorry\|oops\|axiomatization" *.thy
echo "== session closure (expect only Pure, HOL, HOL-Library and FrameStewart_CTS)"
isabelle sessions -d . FrameStewart_CTS
echo "== clean build"
isabelle build -c -v -d . FrameStewart_CTS 2>&1 | tee build_log.txt
