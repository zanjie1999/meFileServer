import unittest
from pathlib import PureWindowsPath
from urllib.parse import unquote

import meFileServer


class TestDriveLetterInRelativePath(unittest.TestCase):
    def test_rejects_drive_letter_in_middle_segment(self):
        with self.assertRaises(ValueError):
            meFileServer.normalize_relative_path("a/C:/Windows/win.ini")

    def test_rejects_percent_encoded_drive_letter_from_webdav(self):
        decoded = unquote("a/C%3A/Windows/win.ini")
        with self.assertRaises(ValueError):
            meFileServer.normalize_relative_path(decoded)

    def test_rejects_colon_in_segment(self):
        with self.assertRaises(ValueError):
            meFileServer.normalize_relative_path("folder/file.txt:stream")

    def test_allows_normal_relative_path_and_stays_under_root(self):
        rel = meFileServer.normalize_relative_path("docs/a.txt")
        self.assertEqual(rel, "docs/a.txt")
        resolved = meFileServer.resolve_relative_path(PureWindowsPath("D:/Share"), rel)
        self.assertEqual(resolved, PureWindowsPath("D:/Share/docs/a.txt"))


if __name__ == "__main__":
    unittest.main()
