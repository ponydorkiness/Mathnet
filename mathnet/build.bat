@echo off
rem Needs gcc (MinGW). Makes mathnet.exe. Keep mathnet.txt next to it.
cd /d "%~dp0"
gcc -O2 -static -mwindows mathnet.c -o mathnet.exe -lgdiplus -lcomdlg32 -lgdi32 -Wl,--stack,67108864 && echo Built mathnet.exe
