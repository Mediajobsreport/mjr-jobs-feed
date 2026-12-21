"""Regression tests for the MJR pre-import rules, based on manual review cases."""
import json
import tempfile
import unittest
from datetime import timedelta
from pathlib import Path
from unittest.mock import patch

from test_ats_regressions import crawler, Response


DESCRIPTION = "<p>" + ("Produce and edit local media content with the station team. " * 12) + "</p>"


def job(title, company="Audacy", category="Digital", industry="Radio", description=DESCRIPTION,
        url="https://example.test/job/1", source="https://example.test/jobs",
        city="Orlando", state="FL", typ="Full Time"):
    return crawler.Job("1", title, company, description, crawler.TODAY, typ, category,
                       url, source, city=city, state=state, country="US")


def gate(j, industry="Radio"):
    rows = [{"Company": j.company, "URL": j.source, "Industry": industry}]
    return crawler.apply_preimport_rules([j], crawler._source_industry_map(rows))


class PreimportQualityTests(unittest.TestCase):
    def test_review_category_examples(self):
        cases = [
            ("News Writer", "Audacy", "Radio", "Journalism", "Radio"),
            ("Executive Producer", "Audacy", "Radio", "Sales & Marketing", "Radio"),
            ("News Producer", "Gray Media", "Television", "Sales & Marketing", "Television"),
            ("SPORTS ANCHOR/REPORTER - WAVE+WDRB", "Gray Media", "Television", "Journalism", "Television"),
            ("Traffic Reporter", "Cox Media Group", "Television", "Journalism", "Television"),
            ("Traffic Anchor", "Audacy", "Radio", "Journalism", "Radio"),
            ("Master Control Operator", "TEGNA", "Television", "Engineering", "Television"),
            ("Technical Director", "Spectrum Networks", "Television", "Engineering", "Television"),
            ("News Technology Coordinator", "WPXI", "Television", "Digital", "Engineering"),
            ("Podcast Account Executive", "Salem Media Group", "Radio", "Radio", "Sales & Marketing"),
            ("Manager Activation Group", "Audacy", "Radio", "Radio", "Sales & Marketing"),
            ("Account Manager - Digital (Social Media)", "Burson", "Public Relations", "Sales & Marketing", "Sales & Marketing"),
            ("NTR Event Director", "Urban One", "Radio", "Radio", "Sales & Marketing"),
            ("Cleanup Artist", "The Walt Disney Studios", "Television", "Digital", "Film Production"),
            ("Staff Reporter", "Hearst Newspapers", "Journalism", "Digital", "Journalism"),
            ("Digital Producer", "TEGNA", "Television", "Sales & Marketing", "Digital"),
            ("Finance Systems Support Analyst", "Financial Times", "Journalism", "Engineering", "Engineering"),
            ("Data Platform Engineer (Account Executive)", "Burson", "Public Relations", "Sales & Marketing", "Engineering"),
        ]
        for title, company, industry, old, expected in cases:
            with self.subTest(title=title):
                j = job(title, company, old)
                kept, rejected = gate(j, industry)
                self.assertEqual(rejected, [])
                self.assertEqual(kept[0].category, expected)

    def test_hr_finance_and_internships_preserved(self):
        for title in ("HRIS Analyst", "Recruiting Coordinator", "Payroll Manager", "Financial Analyst",
                      "HR Business Partner - Sales", "Chief Financial Officer", "Controllership Manager"):
            with self.subTest(title=title):
                j = job(title, category="Radio")
                self.assertEqual(gate(j)[0][0].category, "Business Office")
        j = job("Finance Intern", category="Business Office")
        kept, rejected = gate(j)
        self.assertEqual(rejected, [])
        self.assertEqual((kept[0].category, kept[0].jobtype), ("Internships", "Internship"))
        j = job("Creative internships (Dutch speaking)", "Ogilvy", "Public Relations")
        self.assertEqual(gate(j, "Public Relations")[0][0].category, "Internships")

    def test_clearly_nonmedia_rejected_media_kept(self):
        rejects = [
            ("Ticket Sales Representative", "AEG Worldwide", DESCRIPTION),
            ("Customer Care Representative", "AEG Worldwide", DESCRIPTION),
            ("Private Event Rental Manager", "AEG Worldwide", DESCRIPTION),
            ("Youth Soccer Coach", "AEG Worldwide", DESCRIPTION),
            ("Workforce Planning Analyst", "Live Nation Entertainment", "Manage scheduling for the ticketing contact center."),
            ("Venue Maintenance Technician", "Live Nation Entertainment", DESCRIPTION),
            ("Construction Project Manager", "Meruelo Media", "Manage Meruelo construction projects."),
            ("Hotel Housekeeper", "Disney / ABC", DESCRIPTION),
            ("Ride Operator", "ESPN", DESCRIPTION),
            ("Real Estate Portfolio Manager", "Media Employer", DESCRIPTION),
        ]
        for title, company, desc in rejects:
            with self.subTest(title=title):
                kept, rejected = gate(job(title, company, description=desc))
                self.assertEqual(kept, [])
                self.assertTrue(rejected)
        for title, company in [
            ("Concert Production Manager", "Live Nation Entertainment"),
            ("Broadcast Engineer", "AEG Worldwide"),
            ("Marketing Manager", "AEG Worldwide"),
            ("HR Manager", "AEG Worldwide"),
            ("Financial Analyst", "Meruelo Media"),
            ("Podcast Account Executive", "Salem Media Group"),
        ]:
            with self.subTest(title=title):
                self.assertEqual(gate(job(title, company))[1], [])

    def test_titles_cleanup_and_recovery(self):
        j = job("Broadcast Operations Manager - Curtis Media Group - Career Page", "Curtis Media")
        self.assertEqual(gate(j)[0][0].title, "Broadcast Operations Manager")
        j = job("News Producer - WXYZ", "Example Media")
        self.assertEqual(gate(j)[0][0].title, "News Producer - WXYZ")
        j = job("Weber Shandwick Careers", "Weber Shandwick",
                description="<h2>Analytics & Intelligence Intern</h2>" + DESCRIPTION)
        kept, rejected = gate(j, "Public Relations")
        self.assertEqual(rejected, [])
        self.assertEqual(kept[0].title, "Analytics & Intelligence Intern")
        self.assertEqual(kept[0].jobtype, "Internship")
        j = job("Stingray Jobs", "Stingray")
        self.assertTrue(gate(j)[1])

    def test_nypr_observed_flattened_title_layout(self):
        for title, start in [
            ("Major Gifts Officer", "Major Gifts Officer New York Public Radio – home to WNYC"),
            ("Digital Producer", "Digital Producer WNYC & Gothamist newsroom New York Public Radio"),
            ("Politics Editor", "Politics Editor WNYC/Gothamist Newsroom"),
            ("Supervising Senior Producer, Weekends", "Description Supervising Senior Producer, Weekends WNYC"),
        ]:
            with self.subTest(title=title):
                j = job("New York Public Radio Careers", "New York Public Radio", description=start + " " + DESCRIPTION)
                kept, rejected = gate(j)
                self.assertEqual(rejected, [])
                self.assertEqual(kept[0].title, title)

    def test_stingray_selects_actual_detail_heading(self):
        source = {"Company": "Stingray", "Industry": "Radio", "URL": "https://jobs.stingray.com/career-opportunities/"}
        def request(method, url, **kwargs):
            if "career-opportunities" in url:
                return Response(text='<a href="/job/producer/">Open job</a>')
            return Response(text="<h1>Stingray Jobs</h1><h2>Open Position at Stingray</h2>"
                            "<main><h2>Radio Producer</h2>" + DESCRIPTION + "</main>")
        with patch.object(crawler, "req", request):
            jobs = crawler.stingray_jobs(source)
        self.assertEqual([j.title for j in jobs], ["Radio Producer"])

    def test_exact_url_prefers_direct_and_cross_source_duplicate_is_conservative(self):
        direct = job("News Producer", "TEGNA", "Television", url="https://tegna.test/job/1")
        third = job("News Producer", "TEGNA Inc.", "Television", url="https://careers.rtdna.org/job/2",
                    source="https://careers.rtdna.org/jobs")
        other_market = job("News Producer", "TEGNA", "Television", city="Dallas", state="TX",
                           url="https://careers.rtdna.org/job/3", source="https://careers.rtdna.org/jobs")
        other_direct = job("News Producer", "TEGNA", "Television", url="https://tegna.test/job/4")
        kept, dupes = crawler._verified_cross_source_duplicates([direct, third, other_market])
        self.assertEqual(kept, [direct, other_market])
        self.assertEqual(len(dupes), 1)
        kept, dupes = crawler._verified_cross_source_duplicates([direct, other_direct, third])
        self.assertEqual(len(kept), 3)
        self.assertFalse(dupes)
        third.url = direct.url
        self.assertEqual(crawler._prefer_direct_urls([direct, third]), [direct])

    def test_cached_rejected_job_purged_even_on_unrelated_targeted_run(self):
        old_bad = job("Ticket Sales Representative", "AEG Worldwide", url="https://example.test/bad")
        old_good = job("Master Control Operator", "TEGNA", "Engineering", url="https://example.test/good")
        old_hr = job("HRIS Analyst", "Audacy", "Radio", url="https://example.test/hr")
        expired = job("News Producer", "Audacy", "Radio", url="https://example.test/expired")
        expired.date = crawler.TODAY - timedelta(days=14)
        with tempfile.TemporaryDirectory() as d:
            state = Path(d) / "state.json"
            def record(j):
                return {"misses": 0, "last_seen": crawler.TODAY.isoformat(),
                        "job": {**j.__dict__, "date": j.date.isoformat()}}
            state.write_text(json.dumps({j.url: record(j) for j in (old_bad, old_good, old_hr, expired)}))
            events = []
            with patch.object(crawler, "STATE_FILE", state), patch.object(crawler, "MJR_TARGET_COMPANY_KEYS", {"unrelated"}):
                jobs = crawler.stateful([], {}, events)
                self.assertEqual({j.title: j.category for j in jobs}, {
                    "Master Control Operator": "Television", "HRIS Analyst": "Business Office"})
                saved = json.loads(state.read_text())
                self.assertNotIn(old_bad.url, saved)
                self.assertNotIn(expired.url, saved)
                self.assertEqual(saved[old_good.url]["misses"], 0)
                self.assertEqual(saved[old_good.url]["job"]["category"], "Television")
                self.assertTrue(any(e[0] == "preimport_rejected" for e in events))

    def test_xml_mapping_unchanged_and_quality_events_logged(self):
        j = job("Master Control Operator", "TEGNA", "Engineering")
        events = []
        jobs, rejected = crawler.apply_preimport_rules([j], {}, events)
        self.assertFalse(rejected)
        with tempfile.TemporaryDirectory() as d:
            output = Path(d) / "test.xml"
            quality = Path(d) / "test.csv"
            with patch.object(crawler, "OUTFILE", output), patch.object(crawler, "QUALITY_FILE", quality):
                crawler.write_xml(jobs)
                crawler.write_quality_report(jobs, set(), [], [], events)
            xml = output.read_text()
            self.assertIn("<category>Television</category>", xml)
            self.assertNotIn("<tags", xml)
            self.assertIn("preimport_category_corrected", quality.read_text())


if __name__ == "__main__":
    unittest.main()
