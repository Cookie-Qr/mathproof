@echo off
setlocal
powershell.exe -NoProfile -File "%~dp0verify.ps1"
set "result=%errorlevel%"
echo.
echo Report: %~dp0logs\verify.log
pause
exit /b %result%
