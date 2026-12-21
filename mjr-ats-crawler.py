from datetime import datetime
import time
import random
import os
#!/usr/bin/env python3
import csv, hashlib, html, json, os, re, time
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from datetime import date, timedelta
from pathlib import Path
from zoneinfo import ZoneInfo
from urllib.parse import parse_qs, urlencode, urljoin, urlparse, urlunparse, unquote, quote

import requests
from bs4 import BeautifulSoup, Comment
from dateutil import parser as dtparser

try:
    from playwright.sync_api import sync_playwright
except Exception:
    sync_playwright = None



TODAY = date.today()
WINDOW_DAYS = int(os.getenv("MJR_WINDOW_DAYS", "30"))
CUTOFF = TODAY - timedelta(days=WINDOW_DAYS)
REGULAR_LIFE_DAYS = 14
INTERNSHIP_LIFE_DAYS = 30

# These portals enumerate currently open postings. Refresh their jobs while the
# employer continues to list them, then let removed jobs expire after 15 days.
LIVE_JOB_BOARD_COMPANIES = {
    "adams radio group",
    "american public media group",
    "audacy",
    "ascap",
    "beasley media group",
    "believe",
    "bmg",
    "bmi",
    "cogeco media",
    "concord",
    "cook media global",
    "curtis media",
    "cumulus media",
    "dick broadcasting company",
    "distrokid",
    "good karma brands",
    "lotus",
    "meruelo media",
    "new york public radio",
    "nrg media",
    "norsan media",
    "onerpm",
    "reservoir media",
    "salem media group",
    "saga communications",
    "sesac",
    "sony music entertainment",
    "siriusxm",
    "soundcloud",
    "soundexchange",
    "spanish broadcasting system",
    "splice",
    "sun broadcasting",
    "urban one",
}

def retention_days(jobtype_value):
    return INTERNSHIP_LIFE_DAYS if jobtype_value == "Internship" else REGULAR_LIFE_DAYS

def feed_cutoff(jobtype_value):
    return TODAY - timedelta(days=retention_days(jobtype_value))

def job_is_fresh(j):
    if clean(j.company).casefold() in LIVE_JOB_BOARD_COMPANIES:
        return bool(j.date and j.date <= TODAY)
    return bool(j.date and (TODAY - j.date).days < retention_days(j.jobtype))

SOURCES_FILE = Path(os.getenv("MJR_SOURCES", "mjr-ats-sources.csv"))
OUTFILE = Path(os.getenv("MJR_OUTPUT", "mjr-jboard-master.xml"))
AUDITFILE = Path(os.getenv("MJR_AUDIT", "mjr-ats-audit.csv"))
STATE_FILE = Path(os.getenv("MJR_STATE", "mjr-job-state.json"))
QUALITY_FILE = Path(os.getenv("MJR_QUALITY_REPORT", "mjr-job-quality-report.csv"))
CAREERONESTOP_DIAGNOSTIC = Path(os.getenv("MJR_CAREERONESTOP_DIAGNOSTIC", "mjr-careeronestop-diagnostic.json"))
CAREERONESTOP_SOURCE = "https://www.careeronestop.org/"
CAREERONESTOP_LOGO = "https://raw.githubusercontent.com/mediajobsreport/mjr-jobs-feed/main/images/careeronestop-logo.jpg"

SESSION = requests.Session()
SESSION.headers.update(
    {"User-Agent": "MJR-Jobs-Feed/1.0 (+https://www.mediajobsreport.com)"}
)

APPROVED = {
    "Business Office",
    "Digital",
    "Engineering",
    "Film Production",
    "Internships",
    "Journalism",
    "Management",
    "Music Industry",
    "Public Media / Higher Ed",
    "Public Relations",
    "Radio",
    "Sales & Marketing",
    "Television",
    "Voiceover",
}


def _repair_mojibake(s):
    """Repair common UTF-8-as-Windows-1252 artifacts without rewriting prose."""
    text = str(s or "")
    replacements = {
        "\u00c2\u00a0": " ", "\u00c2 ": " ",
        "\u00e2\u0080\u0098": "‘", "\u00e2\u0080\u0099": "’",
        "\u00e2\u0080\u009c": "“", "\u00e2\u0080\u009d": "”",
        "\u00e2\u0080\u0093": "–", "\u00e2\u0080\u0094": "—",
        "\u00e2\u0080\u00a6": "…",
        "\u00e2\u0084\u00a2": "™", "\u00c2\u00a9": "©", "\u00c2\u00ae": "®",
        "\u00c3\u00a1": "á", "\u00c3\u00a9": "é", "\u00c3\u00ad": "í",
        "\u00c3\u00b3": "ó", "\u00c3\u00ba": "ú", "\u00c3\u00b1": "ñ",
        "\u00c3\u00bc": "ü", "\u00c3\u00a8": "è", "\u00c3\u00a0": "à",
        "\u00c3\u0081": "Á", "\u00c3\u0089": "É", "\u00c3\u008d": "Í",
        "\u00c3\u0093": "Ó", "\u00c3\u009a": "Ú", "\u00c3\u0091": "Ñ",
    }
    for broken, fixed in replacements.items():
        text = text.replace(broken, fixed)
    return text


def clean(s):
    return re.sub(r"\s+", " ", _repair_mojibake(html.unescape(s or ""))).strip()


def strip_html(s):
    return clean(BeautifulSoup(s or "", "html.parser").get_text(" "))


def format_description(s):
    """Preserve useful source formatting while removing unsafe/noisy markup.

    The resulting string is safe HTML intended for the XML description field.
    Paragraphs, headings, line breaks, lists and basic emphasis are retained.
    Scripts, styles, forms, buttons, images and all attributes are removed.
    """
    raw = _repair_mojibake(html.unescape(str(s or ""))).strip()
    if not raw:
        return ""

    soup = BeautifulSoup(raw, "html.parser")

    for comment in soup.find_all(string=lambda value: isinstance(value, Comment)):
        comment.extract()

    for bad in soup.find_all([
        "script", "style", "noscript", "iframe", "form", "button",
        "input", "select", "textarea", "svg", "canvas", "img",
    ]):
        bad.decompose()

    allowed = {
        "p", "br", "ul", "ol", "li",
        "strong", "b", "em", "i",
        "h2", "h3", "h4", "h5",
    }

    # Remove attributes and unwrap non-structural tags rather than deleting
    # their text. This keeps employer wording while avoiding source CSS/classes.
    for tag in list(soup.find_all(True)):
        if tag.name in allowed:
            tag.attrs = {}
        else:
            tag.unwrap()

    out = str(soup).strip()

    # If the source was plain text, preserve its line structure as HTML instead
    # of collapsing it into one block.
    if not re.search(r"<(?:p|br|ul|ol|li|h[2-5])\b", out, re.I):
        text = BeautifulSoup(out, "html.parser").get_text("\n")
        lines = [html.escape(x.strip()) for x in text.splitlines() if x.strip()]
        if len(lines) > 1:
            out = "".join(f"<p>{line}</p>" for line in lines)
        else:
            out = f"<p>{lines[0]}</p>" if lines else ""

    # Some ATS endpoints return an entire multi-section posting inside one
    # paragraph. Restore section boundaries without changing employer text.
    # This is intentionally limited to long, sparsely structured descriptions.
    structural = len(re.findall(r"<(?:p|li|ul|ol|h[2-5]|br)\b", out, re.I))
    if len(strip_html(out)) > 700 and structural < 2:
        text = BeautifulSoup(out, "html.parser").get_text(" ")
        headings = [
            "About Suno", "About the Role", "About the Job", "About Us",
            "Position Summary", "Position Overview", "Job Summary",
            "Overview", "Responsibilities", "Major Responsibilities",
            "Key Responsibilities", "Primary Responsibilities",
            "Duties and Responsibilities", "What You'll Do", "What You’ll Do",
            "Your day-to-day", "Your Day-to-Day", "Qualifications",
            "Required Qualifications", "Preferred Qualifications",
            "Required Skills", "Required Skills/Knowledge",
            "Skills and Qualifications", "What You'll Need", "What You’ll Need",
            "Education", "Experience", "Benefits", "Additional Notes",
            "Work Option", "Work Location", "Physical Requirements",
            "Equal Opportunity Employer",
        ]
        marker = re.compile(
            r"(?<![A-Za-z])(" +
            "|".join(re.escape(x) for x in sorted(headings, key=len, reverse=True)) +
            r")(?:\s*:)?(?=\s)",
            re.I,
        )
        matches = list(marker.finditer(text))
        if len(matches) >= 2:
            pieces = []
            if clean(text[:matches[0].start()]):
                pieces.append(f"<p>{html.escape(clean(text[:matches[0].start()]))}</p>")
            for index, match in enumerate(matches):
                end = matches[index + 1].start() if index + 1 < len(matches) else len(text)
                body = clean(text[match.end():end])
                pieces.append(f"<h3>{html.escape(clean(match.group(1)))}</h3>")
                if body:
                    pieces.append(f"<p>{html.escape(body)}</p>")
            out = "".join(pieces)

    return out


def pdate(v):
    if not v:
        return None

    s = clean(v)
    # Workday's "30+ Days Ago" is a lower bound, not a calendar day.
    # Fuzzy parsing can otherwise turn it into day 30 of this month and
    # clamp that future date to TODAY, making stale jobs appear new.
    m = re.search(r"(\d+)\s*\+?\s+days?\s+ago", s, re.I)
    if m:
        return TODAY - timedelta(days=int(m.group(1)))

    if "today" in s.lower():
        return TODAY

    if "yesterday" in s.lower():
        return TODAY - timedelta(days=1)

    try:
        parsed = dtparser.parse(s, fuzzy=True).date()
        # ATS feeds occasionally expose future dates due to timezone/parser quirks.
        # A job cannot have been posted after the crawl date, so clamp to TODAY.
        if parsed > TODAY:
            return TODAY
        return parsed
    except Exception:
        return None


def _req_raw(method, url, **kw):
    timeout = kw.pop("timeout", 15)
    tries = max(1, min(4, int(kw.pop("tries", 4))))
    last_retryable = None
    for n in range(tries):
        try:
            r = SESSION.request(method, url, timeout=timeout, **kw)
            if r.status_code in (429, 500, 502, 503, 504):
                last_retryable = RuntimeError(f"HTTP {r.status_code} for {url}")
                if n < tries - 1:
                    time.sleep(2**n)
                    continue
                raise last_retryable
            r.raise_for_status()
            return r
        except requests.RequestException:
            if n == tries - 1:
                raise
            time.sleep(2**n)

    # Defensive guard: never allow a failed request path to return None.
    # Callers expect a response object and may immediately access .text/.json().
    if last_retryable:
        raise last_retryable
    raise RuntimeError(f"Request failed without a response for {url}")




def req(method, url, **kw):
    _v28_before_request(url)
    last = None
    for attempt in range(3):
        try:
            r = _req_raw(method, url, **kw)
            status = getattr(r, "status_code", 200)
            if status in (429, 500, 502, 503, 504) and attempt < 2:
                last = RuntimeError(f"HTTP {status} for {url}")
                time.sleep(_v28_backoff_seconds(attempt))
                continue
            return r
        except Exception as e:
            last = e
            msg = str(e).lower()
            transient = any(x in msg for x in (
                "429","timed out","timeout","temporarily unavailable",
                "connection reset","502","503","504"
            ))
            if transient and attempt < 2:
                time.sleep(_v28_backoff_seconds(attempt))
                continue
            raise
    if last:
        raise last
@dataclass
class Job:
    id: str
    title: str
    company: str
    description: str
    date: date
    jobtype: str
    category: str
    url: str
    source: str
    company_website: str = ""
    logo: str = ""
    work_arrangement: str = "Not Specified"
    city: str = ""
    state: str = ""
    country: str = "US"
    employer_deadline: date | None = None

    @property
    def expiration(self):
        if clean(self.company).casefold() in LIVE_JOB_BOARD_COMPANIES:
            days = 15
        else:
            life = retention_days(self.jobtype)
            days = max(1, life - (TODAY - self.date).days)

        if self.employer_deadline:
            d = (self.employer_deadline - TODAY).days
            if 1 <= d < days:
                days = d

        return days


def jobtype(title, text=""):
    t = clean(title).lower()
    raw = strip_html(text or "")

    # Internship must be indicated by the job title itself. Employer boilerplate
    # often mentions interns/internships and must not reclassify normal jobs.
    if re.search(
        r"\b(intern|internship|internships|student intern|summer intern|"
        r"fall intern|spring intern|co-op intern)\b",
        t,
        re.I,
    ):
        return "Internship"

    # v73: employment type must come from an explicit phrase, not from the
    # unrelated words "part" and "time" appearing somewhere in a long
    # description. Title signals are strongest.
    if re.search(r"\bpart[ -]?time\b|\bparttime\b", t, re.I):
        return "Part Time"
    if re.search(r"\bfull[ -]?time\b|\bfulltime\b", t, re.I):
        return "Full Time"
    if re.search(r"\btemporary\b|\btemp\b", t, re.I):
        return "Temporary"
    if re.search(r"\bcontract(?:or)?\b", t, re.I):
        return "Contract"

    # Prefer structured labels near the beginning of the posting. This handles
    # iCIMS labels such as "Type: Full Time Employee" and
    # "Employment Type: Full-Time" while avoiding benefits boilerplate later.
    opening = raw[:2200]
    structured_patterns = [
        (r"(?:employment|position)\s*type\s*[:\-]?\s*(?:regular\s+)?part[ -]?time", "Part Time"),
        (r"(?:employment|position)\s*type\s*[:\-]?\s*(?:regular\s+)?full[ -]?time", "Full Time"),
        (r"\btype\s*[:\-]?\s*(?:regular\s+)?part[ -]?time(?:\s+employee)?\b", "Part Time"),
        (r"\btype\s*[:\-]?\s*(?:regular\s+)?full[ -]?time(?:\s+employee)?\b", "Full Time"),
    ]
    for pat, value in structured_patterns:
        if re.search(pat, opening, re.I):
            return value

    # Fall back to explicit employment phrases in the opening portion only.
    # If both occur, use whichever explicit phrase appears first.
    signals = []
    for pat, value in [
        (r"\bpart[ -]?time(?:\s+employee)?\b|\bparttime\b", "Part Time"),
        (r"\bfull[ -]?time(?:\s+employee)?\b|\bfulltime\b", "Full Time"),
    ]:
        m = re.search(pat, opening, re.I)
        if m:
            signals.append((m.start(), value))
    if signals:
        signals.sort(key=lambda x: x[0])
        return signals[0][1]

    if re.search(r"\btemporary\b|\btemp\b", opening, re.I):
        return "Temporary"
    if re.search(r"\bcontract(?:or)?\b", opening, re.I):
        return "Contract"

    return "Full Time"


def category(title, desc, industry, company):
    """
    MJR job-category classifier.

    Rule:
      1. Classify by definitive job-title function first.
      2. Use employer/media context to resolve platform-specific titles such as Producer.
      3. Use description context only when the title remains ambiguous.
      4. If still ambiguous, fall back to the employer/source media type (Radio,
         Television, Journalism, Music Industry, or Public Media / Higher Ed).
    """

    t = clean(title).lower()
    d = strip_html(desc).lower()
    c = clean(company).lower()
    ind = clean(industry).lower()

    # Sinclair targeted category corrections.
    if re.search(r"\bsenior paid search strategist\b", title, re.I):
        return "Digital"
    if re.search(r"\bdigital media coordinator\b", title, re.I):
        return "Digital"



    # A short description slice is enough for fallback context without allowing
    # generic employer boilerplate to dominate the classification.
    d_short = d[:2500]
    td = f" {t} {d_short} "

    # Employer/media context is used for platform-specific roles and the final
    # fallback only. Functional titles such as Sales, Engineering, HR, etc.
    # continue to override employer type.
    radio_context = (
        ind == "radio"
        or any(x in c for x in [
            "audacy", "beasley", "bonneville", "cumulus", "iheart",
            "lotus communications", "stingray", "pattison", "evanov",
            "urban one", "siriusxm", "sun broadcasting", "good karma"
        ])
        or re.search(r"\b(radio station|radio group|fm station|am station|broadcast radio)\b", d_short)
    )
    television_context = (
        ind == "television"
        or any(x in c for x in [
            "paramount", "cbs", "fox television", "fox entertainment", "fox tv stations",
            "nexstar", "sinclair", "televisaunivision", "qvc", "hearst television",
            "gray television", "weigel", "telemundo", "disney", "abc"
        ])
        or re.search(r"\b(television station|tv station|newscast|television studio|local television|broadcast television)\b", d_short)
    )

    # ------------------------------------------------------------------
    # 1) INTERNSHIPS
    # ------------------------------------------------------------------
    if re.search(r"\b(intern|internship|fellow|fellowship|trainee program|summer trainee|rotation trainee|praktikant|becario)\b", t):
        return "Internships"

    # Use production duties and film context together for ambiguous studio roles.
    # Corporate, sales and technical roles at studios keep their functional categories.
    film_medium = r"\b(?:feature films?|motion pictures?|theatrical films?|film production|film shoots?|film sets?|animation production)\b"
    film_role = r"\b(?:produc(?:er|tion (?:assistant|coordinator|manager|supervisor|executive|intern))|post[- ]production|cinematograph(?:er|y)|gaffer|grip|storyboard artist|animator|visual effects|vfx|film editor|director of photography|motion picture labs?|production administration|creative assistant)\b"
    film_role_exclusion = r"\b(?:engineer(?:ing)?|software|developer|account(?:ant|ing)?|finance|legal|sales|marketing|human resources|news|radio)\b"
    if not re.search(film_role_exclusion, t) and re.search(film_role, t) and (
        re.search(film_medium, t)
        or (ind == "television" and re.search(film_medium, d_short))
    ):
        return "Film Production"

    # Voice performance belongs in MJR's Voiceover category. Keep the match
    # title-first so ordinary audio engineering, speech testing and AI data
    # validation jobs are not mislabeled as voice talent opportunities.
    if re.search(
        r"\b(voice[ -]?over artist|voice actor|voice actress|voice talent|"
        r"audiobook narrator|audio book narrator|dubbing artist|dubbing actor|"
        r"narration artist|professional narrator)\b",
        t,
    ):
        return "Voiceover"

    # ------------------------------------------------------------------
    # 1A) DEFINITIVE TITLE-FIRST OVERRIDES
    # These titles should not be displaced by broad words in descriptions.
    # ------------------------------------------------------------------
    # Executive/admin support remains Business Office even when the role
    # supports a sales team.
    if re.search(
        r"\b(executive assistant|administrative assistant|personal assistant|"
        r"assistant to (?:the )?(?:president|ceo|cfo|chief executive|chief financial))\b",
        t,
    ):
        return "Business Office"

    # Finance/accounting is the job function even when it supports an ad-sales
    # team. Keep these titles in Business Office before the broad sales match.
    if (
        re.search(
            r"\b(finance|financial|accounting|accountant|accounts payable|"
            r"accounts receivable|payroll|tax)\b",
            t,
        )
        and re.search(r"\b(sales|advertising|ad sales)\b", t)
    ):
        return "Business Office"

    if re.search(r"\b(sales associate|associate,? sales|sales account associate|account associate,? sales|sales representative)\b", t):
        return "Sales & Marketing"

    # Any clear Sales-department title should remain Sales & Marketing.
    if re.search(r"\bsales\b", t) and not re.search(r"\bsalesforce\b", t):
        return "Sales & Marketing"

    if re.search(r"\b(morning show personality|radio personality|air personality|on[- ]air personality)\b", t):
        return "Radio"

    # Generic Program Director is Radio when the posting clearly identifies
    # a radio/public-radio operation. This must precede description fallbacks
    # because public-media fundraising language can otherwise look like Sales.
    if re.search(r"\bprogram director\b", t) and re.search(
        r"\b(public radio|radio station|radio programming|on[- ]air|broadcast programming|fm station|am station|radio network)\b",
        d_short,
    ):
        return "Radio"

    if re.search(r"\b(business supervisor|business director|director,? business|supervisor,? business)\b", t):
        return "Business Office"

    # Master Control is a television operations function in the MJR taxonomy,
    # not Engineering.
    if re.search(r"\b(master control|master control operator|master control supervisor|master control coordinator)\b", t):
        return "Television"

    # Weather/on-air meteorology is a platform role, not generic Journalism.
    if re.search(r"\b(meteorologist|weather anchor|weather reporter|weathercaster|weather forecaster)\b", t):
        if television_context or re.search(r"\b(tv|television|newscast|on-camera|on camera)\b", td):
            return "Television"
        if radio_context or re.search(r"\b(radio|on-air radio|audio broadcast)\b", td):
            return "Radio"
        return "Television"

    # Promotions is a station/platform programming function for MJR.
    if re.search(r"\b(promotions?|promotion)\b", t):
        if television_context or re.search(r"\b(tv|television|newscast|television station)\b", td):
            return "Television"
        if radio_context or re.search(r"\b(radio|fm station|am station|radio station)\b", td):
            return "Radio"

    # Television/studio/broadcast operations identified directly by title.
    if re.search(r"\b(studio tech|studio technician|audio tech|audio technician|ticker operator|broadcasting assistant|broadcast assistant)\b", t):
        if television_context or re.search(r"\b(tv|television|video|studio|broadcasting)\b", td):
            return "Television"

    # Print-production and physical newspaper operations belong in Business Office.
    if re.search(r"\b(warehouse worker|mailroom inserter|mailroom|inserter|packaging team lead|packaging|press operator)\b", t):
        return "Business Office"

    # Production technicians at television operations belong in Television.
    if re.search(r"\bproduction technician\b", t) and television_context:
        return "Television"

    # Assignment-desk jobs at television operations are Television rather than
    # generic Journalism.
    if re.search(r"\bassignment desk(?: assistant| editor| manager| coordinator)?\b", t) and television_context:
        return "Television"

    # Print/digital newsroom editing and news-design titles are Journalism.
    # Keep this title-first so generic business/product language in newspaper
    # descriptions does not push editorial jobs into Business Office.
    if ind == "journalism" and re.search(
        r"\b(news designer|newsroom designer|news editor|editor,? the |"
        r"assignment editor|photo assignment editor|copy editor|visual editor)\b",
        t,
    ):
        return "Journalism"

    # ------------------------------------------------------------------
    # 2) ENGINEERING / IT / SOFTWARE / PROGRAMMING / TECHNICAL SYSTEMS
    #
    # MJR rule: software engineering, computer programming/development, IT,
    # infrastructure, systems, networking, cybersecurity, technical support,
    # data engineering and broadcast engineering all belong in Engineering.
    # This block intentionally runs before Sales, Business Office and Digital.
    # ------------------------------------------------------------------
    if re.search(
        r"\b("
        r"software engineer|software engineering|software developer|software development|"
        r"application developer|applications developer|web developer|frontend developer|"
        r"front-end developer|backend developer|back-end developer|full stack developer|"
        r"full-stack developer|mobile developer|computer programmer|software programmer|programmer|"
        r"developer advocate|development engineer|qa engineer|quality assurance engineer|"
        r"data engineer|data scientist|machine learning engineer|ml engineer|ai engineer|"
        r"devops|site reliability|site reliability engineer|sre|"
        r"cybersecurity|cyber security|information security|application security|app security|"
        r"security engineer|security analyst|security architect|security operations|soc analyst|"
        r"cloud engineer|cloud architect|cloud infrastructure|"
        r"ai architect|ai lead architect|artificial intelligence architect|machine learning architect|"
        r"technology architect|platform architect|software and platforms architecture|"
        r"solutions architect|solution architect|software architect|platform architect|"
        r"enterprise architect|data architect|technical architect|systems architect|"
        r"information technology|information systems|\bit manager\b|\bit director\b|"
        r"it engineer|it technician|it support|desktop support|help desk|service desk|"
        r"systems engineer|system engineer|systems administrator|system administrator|"
        r"network engineer|network administrator|network operations|networking engineer|"
        r"infrastructure engineer|infrastructure manager|infrastructure architect|"
        r"database administrator|database engineer|dba|"
        r"salesforce developer|salesforce administrator|salesforce admin|salesforce engineer|"
        r"salesforce business analyst|business systems analyst|systems analyst|technical analyst|"
        r"technology innovation|agile technical coach|agile delivery lead|"
        r"broadcast engineer|chief engineer|maintenance engineer|rf engineer|audio engineer|"
        r"video engineer|studio engineer|field engineer|transmission engineer|"
        r"broadcast technician|studio technician|maintenance technician|maintenance tech|"
        r"audio technician|broadcast audio|technical maintenance|technical director|"
        r"technical operations|transmission|transmitter|"
        r"systems technician|av technician|audiovisual technician|electronics technician"
        r")\b",
        t,
    ):
        return "Engineering"

    # Any engineer/engineering title is Engineering under MJR's category rules.
    if re.search(r"\bengineer(?:ing)?\b", t):
        return "Engineering"

    # MJR treats programming/development roles as Engineering. Internship and
    # fellowship titles have already been handled above.
    if re.search(r"\bdeveloper\b", t):
        return "Engineering"

    # Vague IT/technical titles can use a small amount of description context.
    if re.search(r"\b(technician|analyst|administrator|architect|specialist|manager|director|scrum master|agile coach)\b", t) and re.search(
        r"\b("
        r"information technology|information systems|software development|software engineering|"
        r"computer programming|network infrastructure|networking|cybersecurity|cyber security|"
        r"cloud infrastructure|systems administration|technical support|help desk|service desk|"
        r"broadcast systems|broadcasting systems|production systems|transmitter|transmission|"
        r"database administration|application development|systems engineering|"
        r"technology innovation|enterprise applications|technical architecture|"
        r"cloud-native|cloud native|devops|kubernetes|terraform|software platforms?"
        r")\b",
        d_short,
    ):
        return "Engineering"

    # ------------------------------------------------------------------
    # 2) SALES / MARKETING / PROMOTIONS / REVENUE

    # Strong title-first Sales & Marketing rules.
    # "Digital" does not override the core function when the job is sales,
    # advertising, marketing, account management, partnerships or revenue.
    if re.search(
        r"\b("
        r"digital sales|digital media sales|digital advertising sales|digital ad sales|"
        r"digital sales consultant|digital sales manager|digital sales executive|"
        r"digital marketing consultant|digital marketing manager|digital marketing coordinator|"
        r"digital marketing specialist|digital marketing strategist|"
        r"digital account executive|digital account manager|digital client partner|"
        r"integrated marketing|integrated sales|media sales|advertising sales|ad sales|"
        r"account executive|account manager|sales executive|sales manager|sales consultant|"
        r"sales coordinator|account coordinator|business development|revenue|"
        r"sponsorship sales|sponsorships|partnership sales|client partner|client services|"
        r"customer success|brand marketing|performance marketing|paid media|"
        r"advertising operations|ad operations|commercial sales|commercial partnerships"
        r")\b",
        t,
    ):
        return "Sales & Marketing"

    # Sales-function titles must resolve before generic coordinator/admin rules.
    # Handles both "Sales Coordinator" and ATS-style "Coordinator, Sales" titles.
    # ------------------------------------------------------------------
    if re.search(
        r"\b("
        r"account executive|account manager|account coordinator|"
        r"sales executive|sales manager|sales director|sales assistant|"
        r"sales representative|sales consultant|sales coordinator|sales development representative|"
        r"sales operations analyst|head of ad sales|podcast ad sales|paid media partnerships|advertising operations|ad product commercialization|"
        r"physical sales coordinator|media consultant|marketing consultant|"
        r"advertising consultant|advertising coordinator|ad sales coordinator|"
        r"media sales|advertising sales|digital sales|local sales|national sales|"
        r"business development|business development coordinator|"
        r"revenue manager|revenue director|revenue operations|revenue coordinator|"
        r"marketing|growth marketing|performance marketing|product marketing|"
        r"marketing manager|marketing director|marketing coordinator|"
        r"marketing specialist|marketing assistant|brand marketing|brand manager|"
        r"brand ambassador|"
        r"event marketing|event marketing coordinator|field marketing|"
        r"affiliate sales|partnership sales|partnerships coordinator|"
        r"sponsorship sales|sponsorship manager|sponsorship coordinator|"
        r"client services|client services coordinator|client success|"
        r"customer success|customer success coordinator|digital client partner|"
        r"visual sales lead|gerente comercial ventas|accounts executive"
        r")\b",
        t,
    ):
        return "Sales & Marketing"

    # ATS titles frequently put "Coordinator" first, followed by the function.
    if re.search(
        r"\bcoordinator\s*,?\s*("
        r"sales|physical sales|marketing|digital marketing|advertising|"
        r"business development|revenue|sponsorships?|"
        r"partnerships?|client services|customer success|account"
        r")\b",
        t,
    ):
        return "Sales & Marketing"

    # Strategy/insights roles tied directly to audience, brand, campaigns or
    # marketing are Sales & Marketing rather than Journalism or a platform fallback.
    if re.search(r"\b(strategy|strategic|insights?)\b", t) and re.search(
        r"\b(marketing|consumer insights?|audience insights?|brand strategy|campaigns?|advertising|market research|go-to-market)\b",
        d_short,
    ):
        return "Sales & Marketing"

    # ------------------------------------------------------------------
    # 3) BUSINESS OFFICE / ADMIN / FINANCE / HR / LEGAL / SCHEDULING
    # ------------------------------------------------------------------
    # People/HR functions should never fall through to Journalism just because
    # their descriptions discuss communications, engagement, or internal content.
    if re.search(
        r"\b("
        r"organizational development|organisation development|employee engagement|"
        r"people & culture|people and culture|total rewards|compensation and benefits|"
        r"benefits manager|benefits specialist|hr specialist|human resources specialist|"
        r"hr service|hr services|hr service representative|human resources service|human resources services|"
        r"talent management|workforce planning|learning and development|learning & development"
        r")\b",
        t,
    ):
        return "Business Office"

    # Physical/corporate security belongs in Business Office. Cyber/information
    # security is already captured by the Engineering block above.
    if re.search(
        r"\b(security officer|security guard|corporate security|physical security|security supervisor)\b",
        t,
    ):
        return "Business Office"

    # Broadcast commercial traffic/continuity is a business-office function.
    # Do not use the word 'traffic' alone: Traffic Anchor/Reporter is handled
    # later as an on-air Radio role.
    if re.search(
        r"\b("
        r"traffic assistant|traffic coordinator|traffic co-ordinator|traffic director|"
        r"traffic specialist|continuity assistant|continuity coordinator|"
        r"continuity co-ordinator|continuity director|continuity specialist"
        r")\b",
        t,
    ):
        return "Business Office"

    if re.search(
        r"\b("
        r"accountant|accounting|accounts payable|accounts receivable|"
        r"finance|financial|controller|payroll|bookkeeper|treasury|tax|"
        r"human resources|hr coordinator|hr manager|hr business partner|"
        r"people operations|people partner|talent acquisition|recruiter|recruiting|"
        r"administrative assistant|administrative coordinator|administrator|"
        r"executive assistant|office assistant|office coordinator|office manager|"
        r"legal|attorney|counsel|paralegal|business affairs|contracts|compliance|"
        r"procurement|purchasing|facilities|receptionist|billing|credit|collections|audit,? risk|risk and advisory|"
        r"operations coordinator|business operations|"
        r"assignment coordinator|assignment co-ordinator|"
        r"scheduling coordinator|schedule coordinator|scheduler|"
        r"resource coordinator|program coordinator|project coordinator"
        r")\b",
        t,
    ):
        return "Business Office"

    # ------------------------------------------------------------------
    # Engineering/IT classification is handled above before Sales/Business Office.
    # ------------------------------------------------------------------

    # ------------------------------------------------------------------
    # 5) PUBLIC RELATIONS / CORPORATE COMMUNICATIONS
    # ------------------------------------------------------------------
    if re.search(
        r"\b("
        r"public relations|publicist|publicity|media relations|press relations|"
        r"corporate communications|communications manager|communications director|"
        r"communications specialist|communications coordinator|"
        r"communications officer|public affairs|press secretary|"
        r"external communications|internal communications"
        r")\b",
        t,
    ):
        return "Public Relations"

    # ------------------------------------------------------------------
    # 6) DIGITAL / PRODUCT / UX / DIGITAL CONTENT
    #
    # Technical IT, software, computer programming, cybersecurity, systems
    # and engineering roles are handled above as Engineering.
    # ------------------------------------------------------------------
    if re.search(
        r"\b("
        r"product manager|product owner|digital product|technology product|"
        r"ux|ui|user experience|user interface|"
        r"digital programming|youtube programming|youtube editor|digital insights|digital business|"
        r"digital social|social content creator|digital & social|digital and social|"
        r"label analytics|crm manager|digital analyst|video partnerships|youtube"
        r")\b",
        t,
    ):
        return "Digital"

    # Traffic Anchor/Reporter is an on-air role and must resolve before the
    # generic Journalism reporter rule. Use posting context to distinguish TV
    # from radio; default to Radio when no television evidence is present.
    if re.search(r"\b(traffic anchor|traffic reporter)\b", t):
        if re.search(
            r"\b(television|tv station|tv newscast|newscast|on camera|on-camera|video broadcast)\b",
            d_short,
        ):
            return "Television"
        return "Radio"

    # Exact newsroom photography title; television employer context wins.
    if t == "photographer":
        return "Television" if television_context else "Journalism"

    # Platform-specific editorial/production titles. Generic Producer should
    # follow the actual media operation instead of defaulting to Journalism.
    if re.search(r"\b(assignment editor|assignment manager)\b", t):
        if television_context:
            return "Television"
        if radio_context:
            return "Radio"
        return "Journalism"

    if re.search(r"\b(producer|associate producer|executive producer|show producer|line producer|segment producer)\b", t):
        # Specialized digital/podcast/streaming producers are handled by their
        # explicit functional wording later; resolve only generic platform roles here.
        if not re.search(r"\b(digital|web|social|podcast|streaming)\b", t):
            if television_context:
                return "Television"
            if radio_context:
                return "Radio"
            if ind == "journalism":
                return "Journalism"

    # 7) JOURNALISM / NEWS / EDITORIAL
    # Place Journalism before platform production so photojournalists,
    # assignment editors, managing editors, etc. do not become Television.
    # ------------------------------------------------------------------
    if re.search(
        r"\b("
        r"reporter|journalist|news anchor|anchor/reporter|anchor reporter|"
        r"multimedia journalist|mmj|correspondent|investigative reporter|"
        r"investigative journalist|bureau chief|"
        r"news editor|managing editor|copy editor|editorial editor|"
        r"news writer|newsroom editor|news director|digital journalist|"
        r"breaking news|photojournalist|news photographer|sports reporter|"
        r"sports anchor|"
        r"fact checker|fact-checker|contributing editor|photo editor|editorial page assistant editor|senior editor"
        r")\b",
        t,
    ):
        return "Journalism"

    # ------------------------------------------------------------------
    # 7) RADIO / ON-AIR / RADIO PROGRAMMING
    # ------------------------------------------------------------------
    if re.search(
        r"\b("
        r"board operator|on[- ]air|air personality|air talent|"
        r"radio host|radio personality|radio announcer|announcer operator|"
        r"talk host|talk/news host|news/talk host|talk show host|"
        r"morning host|morning show host|afternoon host|midday host|night host|"
        r"music director|radio program director|assistant program director|"
        r"radio producer|radio news host|radio news anchor|"
        r"traffic reporter|traffic anchor|traffic producer|update anchor|part[- ]time talent|play[- ]by[- ]play|sports talk host|"
        r"disc jockey|radio dj|radio presenter"
        r")\b",
        t,
    ):
        return "Radio"

    # If the title simply says "host", require radio/audio evidence.
    if re.search(r"\bhost\b", t) and re.search(
        r"\b(radio|audio program|on air|on-air|broadcast radio|radio program)\b",
        td,
    ):
        return "Radio"

    # Generic content creators inherit a television employer/platform unless
    # the title explicitly says digital/social, which is handled as Digital.
    if re.search(r"\bcontent creator\b", t):
        if re.search(r"\b(digital|social|web|youtube)\b", t):
            return "Digital"
        if television_context:
            return "Television"
        if radio_context:
            return "Radio"

    # Media coordinators tied to a television employer/platform are Television.
    if re.search(r"\bmedia coordinator\b", t) and television_context:
        return "Television"

    # Project/seasonal broadcast-assistant and ticker roles are television operations.
    if re.search(r"\b(project employee,? )?(broadcasting assistant|broadcast assistant|ticker operator)\b", t):
        return "Television"

    # ------------------------------------------------------------------
    # 8) TELEVISION / VIDEO PRODUCTION / STUDIO PRODUCTION
    # ------------------------------------------------------------------
    if re.search(
        r"\b("
        r"tv producer|television producer|newscast producer|executive producer|"
        r"associate producer|show producer|line producer|segment producer|"
        r"technical producer|studio manager|studio crew|camera operator|"
        r"videographer|director of photography|video editor|"
        r"production assistant|production coordinator|production manager|"
        r"broadcast director|newscast director|floor director|"
        r"graphics operator|character generator|cg operator|"
        r"control room operator|studio operator"
        r")\b",
        t,
    ):
        return "Television"

    # ------------------------------------------------------------------
    # 9) DIGITAL / WEB / SOCIAL / DESIGN / PRODUCT / PODCAST / STREAMING
    # ------------------------------------------------------------------
    if re.search(
        r"\b("
        r"digital producer|digital editor|digital content|digital writer|"
        r"web producer|web editor|web developer|web designer|"
        r"social media|social producer|social editor|audience development|"
        r"seo|newsletter|podcast producer|podcast editor|podcast manager|"
        r"streaming producer|streaming editor|streaming manager|"
        r"product manager|product owner|mobile product|app product|"
        r"ux|ui|content strategist|digital strategist|ecommerce|e-commerce|"
        r"graphic designer|graphics designer|visual designer|motion designer|"
        r"digital designer|creative designer|multimedia designer|"
        r"content designer|interactive designer|website manager"
        r")\b",
        t,
    ):
        return "Digital"

    # Legacy safety net; software/data engineering should already resolve to Engineering above.
    if re.search(
        r"\b("
        r"software engineer|software developer|data engineer|data scientist|"
        r"machine learning engineer|frontend engineer|front-end engineer|"
        r"backend engineer|back-end engineer|full stack engineer|full-stack engineer|"
        r"mobile engineer|web engineer"
        r")\b",
        t,
    ):
        return "Digital"

    # ------------------------------------------------------------------
    # 10) MUSIC INDUSTRY FUNCTIONS
    # Specific music-business functions should beat generic management.
    # ------------------------------------------------------------------
    if re.search(
        r"\b("
        r"a&r|artist relations|artist development|artist services|"
        r"record label|label manager|label operations|music publishing|"
        r"publishing administration|music licensing|sync licensing|"
        r"rights management|rights administration|royalties|royalty|"
        r"repertoire|catalog manager|catalog management|music supervisor|"
        r"music coordinator|music operations|music partnerships|"
        r"songwriter relations|writer relations|creative music"
        r")\b",
        t,
    ):
        return "Music Industry"

    # ------------------------------------------------------------------
    # 11) MANAGEMENT
    # Only after functional VP/director titles have had their chance above.
    # ------------------------------------------------------------------
    if re.search(
        r"\b("
        r"general manager|market manager|station manager|regional manager|"
        r"president|chief executive officer|ceo|chief operating officer|coo|"
        r"chief content officer|cco|chief revenue officer|cro|"
        r"chief financial officer|cfo|chief marketing officer|cmo|"
        r"vice president|vp|senior vice president|svp|"
        r"executive vice president|evp|head of"
        r")\b",
        t,
    ):
        return "Management"

    # ------------------------------------------------------------------
    # 12) DESCRIPTION FALLBACKS FOR VAGUE TITLES
    # These are intentionally ordered by job function and kept narrow.
    # ------------------------------------------------------------------

    # ATS shell titles such as "Company Careers" are not real functional titles;
    # use the employer media type rather than incidental newsroom wording.
    if re.search(r"\b(careers?|career opportunities|job opportunities)\b", t):
        if television_context:
            return "Television"
        if radio_context:
            return "Radio"

    # Finance/HR/admin/scheduling.
    if re.search(
        r"\b("
        r"accounts payable|accounts receivable|financial reporting|payroll|"
        r"human resources|talent acquisition|recruiting|administrative support|"
        r"weekly schedules?|staff scheduling|scheduling conflicts|"
        r"commercial inventory|spot placement|commercial logs?|continuity|affidavits?|"
        r"contracts administration|legal services|procurement"
        r")\b",
        d_short,
    ):
        return "Business Office"

    # Engineering/technical systems.
    if re.search(
        r"\b("
        r"broadcasting systems?|broadcast systems?|production systems?|"
        r"transmitter|transmission systems?|technical systems?|"
        r"networking|electronics|audiovisual|telecommunications|"
        r"studio equipment|technical infrastructure"
        r")\b",
        d_short,
    ) and re.search(
        r"\b(maintain|maintenance|repair|troubleshoot|install|commission|technical|technician)\b",
        d_short,
    ):
        return "Engineering"

    # Sales/marketing/promotions.
    if re.search(
        r"\b("
        r"sales revenue|sales cycle|new business development|advertising sales|"
        r"marketing campaigns?|brand activations?|promotional material|"
        r"community events?|sponsorship sales|client relationships?"
        r")\b",
        d_short,
    ):
        return "Sales & Marketing"

    # Journalism.
    if re.search(
        r"\b("
        r"reporting|journalism|journalistic|newsroom|newsgathering|"
        r"investigative reporting|editorial judgment|fact-checking|"
        r"writes? news|news coverage|reporter"
        r")\b",
        d_short,
    ):
        return "Journalism"

    # Radio.
    if re.search(
        r"\b("
        r"radio program|radio station|on-air host|on air host|"
        r"radio news|control board|broadcast automation|playlist|"
        r"audio programming|radio programming"
        r")\b",
        d_short,
    ):
        return "Radio"

    # Television/video production.
    if re.search(
        r"\b("
        r"television production|tv production|newscast production|"
        r"control room|camera operation|video production|studio production|"
        r"direct live broadcasts?|television studio"
        r")\b",
        d_short,
    ):
        return "Television"

    # Digital/web/social/design.
    if re.search(
        r"\b("
        r"digital content|social media|website content|web publishing|"
        r"streaming content|podcast production|seo strategy|"
        r"graphic design|visual design|user experience|digital product"
        r")\b",
        d_short,
    ):
        return "Digital"

    # PR / communications.
    if re.search(
        r"\b("
        r"media relations|press releases?|public relations|"
        r"corporate communications|external communications|public affairs"
        r")\b",
        d_short,
    ):
        return "Public Relations"

    # ------------------------------------------------------------------
    # 13) NARROW EMPLOYER / SOURCE FALLBACKS
    # No generic Radio or Television fallback. That was the source of the
    # CBC/Radio-Canada misclassifications in the previous feed.
    # ------------------------------------------------------------------

    music_company = any(
        x in c
        for x in [
            "sony music",
            "warner music",
            "universal music",
            "atlantic records",
            "republic records",
            "capitol records",
            "columbia records",
            "rca records",
            "epic records",
            "interscope",
            "def jam",
            "motown",
            "ascap",
            "bmi",
            "sesac",
            "onerpm",
            "reservoir media",
            "recording academy",
            "music group",
            "records",
            "music entertainment",
        ]
    )

    if music_company or ind == "music industry":
        return "Music Industry"

    public_media = any(
        x in c
        for x in [
            "npr",
            "pbs",
            "american public media",
            "public broadcasting",
            "public radio",
            "public media",
            "university",
            "college",
            "state university",
        ]
    )

    if public_media or ind in {
        "public media",
        "higher ed",
        "public media / higher ed",
    }:
        return "Public Media / Higher Ed"

    # Final employer/media-type fallbacks. These run only after functional
    # categories such as Sales, Engineering, Business Office, Digital and PR
    # have already had a chance to classify the job.
    if ind == "journalism":
        return "Journalism"

    if ind == "digital":
        return "Digital"

    if television_context or ind == "television":
        return "Television"

    if radio_context or ind == "radio":
        return "Radio"

    return "Business Office"


def infer_country(location, company="", description=""):
    """
    Infer country conservatively from explicit location text.
    Honor explicit countries and Canadian province/place names. Do not let
    unrelated office names in a job description override its location.
    """
    loc = clean(location)
    # Descriptions contain office lists and global boilerplate, not locations.
    s = f" {loc.lower()} "
    if re.search(r"\b(?:united states(?: of america)?|u\.?s\.?a\.?)\b|(?:^|[, /-])us(?:$|[, /-])", loc, re.I):
        return "US"
    if re.search(r"\bcanada\b|(?:^|[, /-])can(?:$|[, /-])", loc, re.I) or loc.upper() == "CA":
        return "CA"
    foreign_countries = {
        "germany": "DE", "united kingdom": "GB", "england": "GB",
        "france": "FR", "india": "IN", "japan": "JP", "china": "CN",
        "australia": "AU", "new zealand": "NZ", "singapore": "SG",
        "mexico": "MX", "brazil": "BR", "italy": "IT", "spain": "ES",
        "ireland": "IE", "netherlands": "NL", "hong kong": "HK",
    }
    for name, code in foreign_countries.items():
        if re.search(r"\b" + re.escape(name) + r"\b", loc, re.I):
            return code

    canadian_abbr = re.search(
        r"(?:^|[, /-])(?:ab|bc|mb|nb|nl|ns|nt|nu|on|pe|qc|sk|yt)(?:$|[, /-])",
        loc.lower(),
    )

    canadian_names = any(
        name in s
        for name in [
            "alberta",
            "british columbia",
            "manitoba",
            "new brunswick",
            "newfoundland",
            "labrador",
            "nova scotia",
            "northwest territories",
            "nunavut",
            "ontario",
            "prince edward island",
            "quebec",
            "saskatchewan",
            "yukon",
            "montreal",
            "montréal",
            "toronto",
            "ottawa",
            "vancouver",
            "calgary",
            "edmonton",
            "winnipeg",
            "halifax",
            "regina",
            "saskatoon",
            "sherbrooke",
            "moncton",
            "rankin inlet",
        ]
    )

    if canadian_abbr or canadian_names:
        return "CA"

    return "US"


def normalize_work_arrangement(description, location, title="", current=""):
    """
    Conservative MJR work-arrangement classifier.

    Remote only when THIS JOB is explicitly remote, or a structured location
    value itself is Remote. Hybrid only when THIS JOB is explicitly hybrid or
    requires a recurring office/remote mix. Otherwise default On-Site.
    """
    desc = strip_html(description).lower()
    loc = clean(location).lower()
    title_low = clean(title).lower()
    s = f" {desc} "

    # A work model stated in the title is the most specific signal available.
    # This fixes titles such as "(Telework/Hybrid)" and "(On-site)" even when
    # employer boilerplate elsewhere mentions other arrangements.
    if re.search(r"\b(?:telework\s*/\s*hybrid|hybrid\s*/\s*telework|hybrid)\b", title_low):
        return "Hybrid"
    if re.search(r"\b(?:on[- ]site|onsite|in[- ]person)\b", title_low):
        return "On-Site"
    if re.search(r"\b(?:fully |100% )?remote\b", title_low):
        return "Remote"

    loc_compact = re.sub(r"\s+", " ", loc).strip()
    if re.search(
        r"^(?:remote|remote[- /](?:us|usa|united states)|us[- /]remote|"
        r"united states[- /]remote|remote,?\s*(?:us|usa|united states))$",
        loc_compact,
        re.I,
    ):
        return "Remote"
    if re.search(r"^(?:hybrid|hybrid[- /].+|.+[- /]hybrid)$", loc_compact, re.I):
        return "Hybrid"

    # Explicit labelled fields beat free-form prose. iCIMS commonly uses
    # "Work Arrangement: Hybrid" near the beginning of the description.
    labelled = re.search(
        r"\bwork\s*(?:arrangement|model|configuration|location|type)\s*:?\s*"
        r"(hybrid|remote|on[- ]?site|onsite|in[- ]person)\b",
        desc[:2600],
        re.I,
    )
    if labelled:
        value = labelled.group(1).lower()
        if "hybrid" in value:
            return "Hybrid"
        if "remote" in value:
            return "Remote"
        return "On-Site"

    # Direct job-level hybrid statements must be evaluated before broader
    # on-site phrases because a hybrid role necessarily mentions an office.
    hybrid_patterns = [
        r"\bthis (?:role|position|job) is hybrid\b",
        r"\bthis is (?:a )?hybrid (?:role|position|job)\b",
        r"\bhybrid (?:role|position|job|schedule|arrangement)\b",
        r"\btelework\s*/\s*hybrid\b",
        r"\bhybrid\s*/\s*telework\b",
        r"\bhybrid work (?:model|schedule|arrangement)\b",
        r"\b(?:work|working) (?:a )?hybrid in[- ]office schedule\b",
        r"\bmix of in[- ]office and remote work\b",
        r"\bcombining remote work and office presence\b",
        r"\bcombination of remote work and office presence\b",
        r"\bpartly remote\b",
        r"\bpartially remote\b",
        r"\b(?:\d+|two|three|four)\s+days? (?:per|a) week in (?:the )?office\b",
    ]
    if any(re.search(p, s) for p in hybrid_patterns):
        return "Hybrid"

    negative_remote_patterns = [
        r"\bnot (?:a )?remote (?:role|position|job)\b",
        r"\bnot remote\b",
        r"\bno remote\b",
        r"\bremote work (?:is )?not (?:available|offered|permitted|allowed)\b",
        r"\bremote (?:work|option|arrangement) (?:is )?not (?:available|offered|permitted|allowed)\b",
        r"\bmust work (?:on[- ]?site|onsite|in[- ]person)\b",
        r"\brequired to work (?:on[- ]?site|onsite|in[- ]person)\b",
        r"\bmust be (?:on[- ]?site|onsite|in[- ]person)\b",
        r"\bno (?:work from home|work[- ]from[- ]home|telework|telecommuting)\b",
    ]
    if any(re.search(p, s) for p in negative_remote_patterns):
        return "On-Site"

    onsite_patterns = [
        r"\brequires? full[- ]time on[- ]site presence\b",
        r"\brequires? full time on site presence\b",
        r"\bthis role requires? full[- ]time on[- ]site\b",
        r"\bthis role requires? full time on site\b",
        r"\bthis (?:position|role|job) is (?:an? )?on[- ]site\b",
        r"\bthis (?:position|role|job) is onsite\b",
        r"\bon[- ]site role\b",
        r"\bon site role\b",
        r"\bonsite role\b",
        r"\bin[- ]person role\b",
        r"\bin person role\b",
        r"\bwork(?:ing)? on[- ]site\b",
        r"\bwork(?:ing)? onsite\b",
        r"\breport(?:s|ing)? (?:daily )?to (?:our|the) .{0,80}(?:office|studio|station|facility)\b",
    ]
    if any(re.search(p, s) for p in onsite_patterns):
        return "On-Site"

    remote_patterns = [
        r"\bthis (?:role|position|job) is (?:fully |100% )?remote\b",
        r"\bthis is (?:a )?(?:fully |100% )?remote (?:role|position|job)\b",
        r"\b(?:role|position|job) is (?:fully |100% )?remote\b",
        r"\b(?:fully |100% )?remote (?:role|position|job)\b",
        r"\bcan be performed (?:fully )?remotely\b",
        r"\bmay be performed (?:fully )?remotely\b",
        r"\bwill be performed (?:fully )?remotely\b",
        r"\bwork remotely from\b",
        r"\bworking remotely from\b",
        r"\bremote[- ]based (?:role|position|job)\b",
        r"\bhome[- ]based (?:role|position|job)\b",
        r"\bthis (?:role|position|job) (?:allows|offers) (?:full[- ]time )?remote work\b",
        r"\beligible to work fully remotely\b",
    ]
    if any(re.search(p, s) for p in remote_patterns):
        return "Remote"

    # During final feed reconciliation, preserve a structured ATS result when
    # the title/description supplies no stronger contradictory statement.
    if current in {"Remote", "Hybrid", "On-Site"}:
        return current
    return "On-Site"


def _discover_workday_endpoint(src_url):
    """Return (host, tenant, site) from a Workday public career URL.

    Handles ordinary tenant hosts plus `myworkdaycenter` aliases by inspecting
    the public landing page for the actual /wday/cxs/{tenant}/{site}/ endpoint.
    """
    u = urlparse(src_url)
    host = u.netloc
    parts = [
        p for p in u.path.split("/")
        if p and p not in ("en-US", "en-CA", "en-GB", "jobs", "details")
    ]
    site = parts[0] if parts else ""
    tenant = host.split(".")[0] if host else ""

    # Normal Workday tenant host.
    if tenant and tenant != "myworkdaycenter" and site:
        return host, tenant, site

    # Alias hosts such as Tribune's myworkdaycenter do not expose the tenant
    # in the hostname. The real cxs tenant is commonly embedded in page state.
    try:
        r = req("GET", src_url)
        raw = html.unescape(r.text or "").replace("\\/", "/")
        pats = [
            r"/wday/cxs/([^/\"'<>\s]+)/([^/\"'<>\s]+)/jobs",
            r'["\']tenant["\']\s*:\s*["\']([^"\']+)["\']',
        ]
        m = re.search(pats[0], raw, re.I)
        if m:
            return host, clean(m.group(1)), clean(m.group(2))

        tm = re.search(pats[1], raw, re.I)
        if tm and site:
            return host, clean(tm.group(1)), site
    except Exception:
        pass

    return host, tenant, site


def _workday_hosts(host):
    """Use the canonical public host discovered from the career URL.

    Workday tenants are not interchangeable across wd5/wd115 aliases. Trying
    the sibling host can return a misleading 422 and obscure the real
    rate-limit or migration state of the configured source.
    """
    return [host]


def _cogeco_media_role(description, country):
    """Accept Cogeco's Canadian media jobs from its shared corporate board."""
    introduction = strip_html(description)[:1800]
    return country == "CA" and bool(re.search(r"\bcogeco m[ée]dia\b", introduction, re.I))


def workday_rendered(src, max_pages=20):
    """Fallback for Workday boards whose public CXS endpoint rejects API calls.

    The public Workday UI can still render listings when its JSON endpoint
    rate-limits non-browser requests. Read the same visible job cards and detail
    drawer without relying on undocumented CXS responses.
    """
    if sync_playwright is None:
        raise RuntimeError("Playwright unavailable for rendered Workday board")

    if os.getenv("MJR_TEST_MODE", "false").lower() == "true":
        max_pages = min(max_pages, 2)

    company = clean(src.get("Company", ""))
    live_board = company.casefold() in LIVE_JOB_BOARD_COMPANIES
    listing_url = clean(src.get("URL", ""))
    out = []
    seen = set()
    browser = None

    def read_text(scope, selector):
        try:
            node = scope.locator(selector).first
            if node.count():
                return clean(node.inner_text(timeout=3000))
        except Exception:
            pass
        return ""

    with sync_playwright() as p:
        browser = p.chromium.launch(
            headless=True,
            args=["--disable-dev-shm-usage", "--no-sandbox"],
        )
        context = browser.new_context(
            user_agent=(
                "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
                "(KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36"
            ),
            viewport={"width": 1440, "height": 1000},
        )
        page = context.new_page()
        page.set_default_timeout(12000)
        page.goto(listing_url, wait_until="domcontentloaded", timeout=45000)
        cards = page.locator("a[data-automation-id='jobTitle']")
        if not cards.count():
            cards = page.locator("a[href*='/job/']")
        cards.first.wait_for(state="visible", timeout=30000)

        page_number = 0
        while page_number < max_pages:
            cards = page.locator("a[data-automation-id='jobTitle']")
            if not cards.count():
                cards = page.locator("a[href*='/job/']")
            entries = cards.evaluate_all(
                """anchors => anchors.map((a, index) => {
                    let node = a, context = "", location = "";
                    for (let i = 0; node && i < 10; i++, node = node.parentElement) {
                        const posted = node.querySelector("[data-automation-id='postedOn']");
                        const loc = node.querySelector("[data-automation-id='locations']");
                        const txt = (node.innerText || "").trim();
                        if (posted || /posted\\s+(?:today|yesterday|\\d+\\+?\\s+days?\\s+ago)/i.test(txt)) {
                            context = txt;
                            location = loc ? (loc.innerText || "").trim() : "";
                            break;
                        }
                    }
                    return {index, href: a.href, title: (a.innerText || "").trim(), context, location};
                })"""
            )
            if not entries:
                break

            parsed_entries = []
            for entry in entries:
                detail_url = clean(entry.get("href") or "")
                if not detail_url or detail_url in seen:
                    continue
                seen.add(detail_url)
                context_text = clean(entry.get("context") or "")
                date_match = re.search(
                    r"posted\s+(today|yesterday|\d+\+?\s+days?\s+ago)",
                    context_text,
                    re.I,
                )
                posted = pdate(date_match.group(1)) if date_match else None
                active_cutoff = (
                    date.min if live_board
                    else feed_cutoff(jobtype(entry.get("title", "")))
                )
                if not posted or posted < active_cutoff:
                    continue
                parsed_entries.append((entry, posted, clean(entry.get("location") or "")))

            if os.getenv("MJR_TEST_MODE", "false").lower() == "true":
                parsed_entries = parsed_entries[:3]

            # Workday boards are posted-date ordered. Stop once a whole card
            # page is outside the active import window.
            if not parsed_entries and all(
                not re.search(
                    r"posted\s+(?:today|yesterday|\d+\+?\s+days?\s+ago)",
                    clean(item.get("context") or ""),
                    re.I,
                )
                or (pdate(re.search(
                    r"posted\s+(today|yesterday|\d+\+?\s+days?\s+ago)",
                    clean(item.get("context") or ""),
                    re.I,
                ).group(1)) or date.min) < (
                    date.min if live_board
                    else feed_cutoff(jobtype(item.get("title", "")))
                )
                for item in entries
            ):
                break

            for entry, posted, listed_location in parsed_entries:
                try:
                    cards = page.locator("a[data-automation-id='jobTitle']")
                    if not cards.count():
                        cards = page.locator("a[href*='/job/']")
                    cards.nth(int(entry.get("index", 0))).click()
                    detail = page.locator("[data-automation-id='jobDetails']")
                    detail.wait_for(state="visible", timeout=15000)

                    title = read_text(detail, "[data-automation-id='jobPostingHeader']")
                    description_node = detail.locator("[data-automation-id='jobPostingDescription']").first
                    description_html = (
                        description_node.inner_html(timeout=5000)
                        if description_node.count() else ""
                    )
                    description_text = clean(
                        BeautifulSoup(description_html, "html.parser").get_text(" ", strip=True)
                    )
                    location = read_text(detail, "[data-automation-id='locations']") or listed_location
                    posted_text = read_text(detail, "[data-automation-id='postedOn']")
                    detail_date_match = re.search(
                        r"posted\s+(today|yesterday|\d+\+?\s+days?\s+ago)",
                        posted_text,
                        re.I,
                    )
                    detail_date = pdate(detail_date_match.group(1)) if detail_date_match else posted
                    detail_url = clean(page.url or entry.get("href") or "")
                    req_id = read_text(detail, "[data-automation-id='requisitionId']")
                    id_match = re.search(r"([A-Z]{1,8}[-_]?\d{3,})", req_id, re.I)
                    identifier = id_match.group(1) if id_match else hashlib.sha1(
                        clean(entry.get("href") or "").encode()
                    ).hexdigest()[:16]
                    remote = read_text(detail, "[data-automation-id='remoteType']")
                    location_text = clean(location)
                    loc_match = re.search(
                        r"\b([A-Z][A-Za-z .'-]+,\s*[A-Z]{2})\b",
                        location_text,
                    )
                    city = "Remote" if re.search(r"remote", remote + " " + location_text, re.I) else (
                        clean(loc_match.group(1)) if loc_match else ""
                    )
                    description = format_description(description_html or description_text)
                    if (
                        title
                        and detail_date
                        and (live_board or detail_date >= CUTOFF)
                        and len(description_text) >= 200
                    ):
                        foreign = re.search(
                            r"\b(london|barcelona|berlin|tokyo|paris|madrid|amsterdam|"
                            r"dublin|singapore|sydney|melbourne|munich|frankfurt|rome|"
                            r"milan|lisbon|vienna|zurich|geneva|brussels|hong kong|"
                            r"united kingdom|england|germany|spain|france|italy|japan|"
                            r"australia|netherlands|ireland|switzerland)\b",
                            location_text.lower(),
                        )
                        country = infer_country(location_text + " " + description_text, company, description)
                        if company.lower() == "cogeco media" and not _cogeco_media_role(
                            description, infer_country(location_text)
                        ):
                            continue
                        if company.lower() == "cogeco media":
                            country = "CA"
                        if not foreign and country in {"US", "CA"}:
                            role_type = jobtype(title, description_text)
                            out.append(Job(
                                identifier,
                                title,
                                company,
                                description,
                                detail_date,
                                role_type,
                                "Internships" if role_type == "Internship"
                                else category(title, description, src.get("Industry", ""), company),
                                clean(entry.get("href") or detail_url),
                                listing_url,
                                listing_url,
                                "",
                                normalize_work_arrangement(description, location_text, title),
                                city,
                                "",
                                country,
                            ))
                except Exception as exc:
                    print(
                        f"Rendered Workday detail skipped for {company}: "
                        f"{type(exc).__name__}: {exc}"
                    )
                finally:
                    try:
                        close = page.locator("[data-automation-id='jobDetailsCloseButton']")
                        if close.count() and close.is_visible():
                            close.click(timeout=5000)
                            page.locator("a[data-automation-id='jobTitle'], a[href*='/job/']").first.wait_for(
                                state="visible", timeout=10000
                            )
                    except Exception:
                        pass

            page_number += 1
            next_button = page.locator("button[aria-label='next']").first
            try:
                if not next_button.count() or not next_button.is_enabled():
                    break
                next_button.click()
                page.wait_for_timeout(350)
            except Exception:
                break

        browser.close()

    if company.lower() == "cogeco media" and seen:
        PUBLIC_BOARD_ENUMERATION[company.lower()] = len(seen)
    print(f"Rendered Workday {company}: pages={page_number} listed={len(seen)} eligible={len(out)}")
    return out


def pbs_workday_rendered(src):
    """Read PBS's public Workday board through its rendered careers UI."""
    if sync_playwright is None:
        raise RuntimeError("Playwright unavailable for PBS Workday board")
    company = src["Company"]
    listing_url = src["URL"]
    out = []
    seen = set()

    with sync_playwright() as p:
        browser = p.chromium.launch(headless=True)
        page = browser.new_page()
        page.goto(listing_url, wait_until="domcontentloaded", timeout=45000)
        page.locator("a[href*='/job/']").first.wait_for(state="visible", timeout=30000)
        entries = page.locator("a[href*='/job/']").evaluate_all(
            """anchors => anchors.map(a => {
                let node = a, context = "";
                for (let i = 0; node && i < 8; i++, node = node.parentElement) {
                    const text = (node.innerText || "").trim();
                    if (/posted\s+(?:today|yesterday|\d+\+?\s+days?\s+ago)/i.test(text)) {
                        context = text;
                        break;
                    }
                }
                return {href: a.href, title: (a.innerText || "").trim(), context};
            })"""
        )

        for entry in entries:
            detail_url = clean(entry.get("href") or "")
            if not detail_url or detail_url in seen:
                continue
            seen.add(detail_url)
            context = clean(entry.get("context") or "")
            date_match = re.search(
                r"posted\s+(today|yesterday|\d+\+?\s+days?\s+ago)",
                context,
                re.I,
            )
            posted = pdate(date_match.group(1)) if date_match else None
            if not posted or posted < CUTOFF:
                continue

            location = ""
            remote_match = re.search(r"\b(Remote)\b", context, re.I)
            city_match = re.search(
                r"\b([A-Z][A-Za-z .'-]+,\s*[A-Z]{2})\b", context
            )
            if remote_match:
                location = "Remote"
            elif city_match:
                location = clean(city_match.group(1))

            try:
                detail_response = req("GET", detail_url)
                detail_soup = BeautifulSoup(detail_response.text, "html.parser")
                structured = None
                for script in detail_soup.find_all("script", type="application/ld+json"):
                    try:
                        value = json.loads(script.string or script.get_text() or "{}")
                    except Exception:
                        continue
                    candidates = value if isinstance(value, list) else [value]
                    structured = next(
                        (item for item in candidates if isinstance(item, dict)
                         and str(item.get("@type", "")).lower() == "jobposting"),
                        None,
                    )
                    if structured:
                        break
                heading = detail_soup.find("h1")
                title = clean((structured or {}).get("title") or (
                    heading.get_text(" ", strip=True) if heading else ""
                ))
                desc_node = detail_soup.select_one(
                    "[data-automation-id='jobPostingDescription'], "
                    "[itemprop='description'], .job-description, .jobdescription, main"
                )
                desc_html = str((structured or {}).get("description") or "")
                if not desc_html and desc_node:
                    desc_html = str(desc_node)
                desc_text = clean(BeautifulSoup(desc_html, "html.parser").get_text(" ", strip=True))
                if not desc_text and desc_node:
                    desc_text = clean(desc_node.get_text(" ", strip=True))
                if not location and structured:
                    location = get_location_from_jsonld(structured)
            except Exception as exc:
                print(f"PBS Workday detail skipped {detail_url}: {type(exc).__name__}")
                continue

            if len(desc_text) < 120:
                continue
            description = format_description(desc_html or desc_text)
            role_type = jobtype(title, desc_text)
            country = "US" if location == "Remote" or location.endswith(", VA") else infer_country(
                context + " " + desc_text, company, description
            )
            if country not in {"US", "CA"}:
                continue
            path = urlparse(detail_url).path.rstrip("/")
            req_match = re.search(r"_(JR\d+)$", path, re.I)
            identifier = req_match.group(1) if req_match else hashlib.sha1(detail_url.encode()).hexdigest()[:16]
            out.append(Job(
                identifier,
                title or clean(entry.get("title") or ""),
                company,
                description,
                posted,
                role_type,
                "Internships" if role_type == "Internship"
                else category(title, description, src.get("Industry", ""), company),
                detail_url,
                listing_url,
                listing_url,
                "",
                normalize_work_arrangement(description, location, title),
                location,
                "",
                country,
            ))
        browser.close()

    print(f"PBS Workday rendered board: enumerated={len(seen)} eligible={len(out)}")
    return out


def bonneville_workday(src):
    """Collect Bonneville openings from every market board linked by its careers page."""
    market_sites = [
        ("Salt Lake City", "BonSaltLake"),
        ("Seattle", "BonSeattle"),
        ("Phoenix", "BonPhoenix"),
        ("Denver", "BonDenver"),
        ("Sacramento", "BonSacramento"),
    ]
    jobs = []
    seen = set()
    errors = []
    for market, site in market_sites:
        market_src = dict(
            src,
            URL=f"https://deseretmanagement.wd1.myworkdayjobs.com/{site}",
        )
        try:
            found = workday(market_src)
            for job in found:
                if job.id not in seen:
                    seen.add(job.id)
                    jobs.append(job)
            print(f"Bonneville {market}: {len(found)} eligible jobs")
        except Exception as exc:
            errors.append(f"{market}: {type(exc).__name__}: {exc}")
            print(f"Bonneville {market}: ERROR {type(exc).__name__}: {exc}")
    print(f"Bonneville multi-market: eligible={len(jobs)} markets_failed={len(errors)}")
    if not jobs and errors:
        raise RuntimeError("; ".join(errors))
    return jobs


def workday(src):
    if clean(src.get("Company", "")).lower() == "pbs":
        return pbs_workday_rendered(src)

    host, tenant, site = _discover_workday_endpoint(src["URL"])

    if not host or not site:
        raise RuntimeError("Workday tenant/site not inferable")

    # For alias hosts, if tenant could not be discovered, try a small set of
    # source-specific known tenant aliases before declaring the source invalid.
    tenant_candidates = [tenant] if tenant and tenant != "myworkdaycenter" else []
    company = clean(src.get("Company", "")).lower()
    live_board = company in LIVE_JOB_BOARD_COMPANIES
    if company == "tribune":
        tenant_candidates += ["tribpub", "tpco", "tribunepublishing"]
    if company == "pbs":
        tenant_candidates += ["vhr-pbs", "pbs"]
    tenant_candidates = list(dict.fromkeys(x for x in tenant_candidates if x))
    cogeco_media = company == "cogeco media"
    search_text = "Cogeco Média" if cogeco_media else ""
    headers = {"Content-Type": "application/json"}
    if cogeco_media:
        headers.update({"Accept": "application/json", "Referer": src["URL"]})

    last_error = None
    chosen = None

    for h in _workday_hosts(host):
        for ten in tenant_candidates:
            ep = f"https://{h}/wday/cxs/{ten}/{site}/jobs"
            try:
                probe = req(
                    "POST",
                    ep,
                    json={
                        "appliedFacets": {},
                        "limit": 20,
                        "offset": 0,
                        "searchText": search_text,
                    },
                    headers=headers,
                ).json()
                if isinstance(probe, dict) and ("jobPostings" in probe or "total" in probe):
                    chosen = (h, ten, ep, probe)
                    break
                if cogeco_media:
                    last_error = ValueError("Workday response did not contain a jobs listing")
            except Exception as e:
                last_error = e
        if chosen:
            break

    if not chosen:
        # A valid Workday landing page can still expose current listings through
        # its rendered UI when the public CXS endpoint rate-limits or rejects
        # the request payload.
        if company in {"tribune", "pbs"}:
            return generic(src)
        if company in {"iheartmedia", "sony pictures entertainment"}:
            # These tenants intermittently return HTTP 429 before the first CXS
            # page. Parse their public landing pages before starting Chromium;
            # the generic parser often finds the same current job cards and
            # avoids turning transient API throttling into a source error.
            try:
                direct = generic(src)
                if direct:
                    return direct
            except Exception as direct_error:
                print(
                    f"Workday direct-page fallback failed for {company}: "
                    f"{type(direct_error).__name__}: {direct_error}"
                )
        try:
            rendered = workday_rendered(src)
            if rendered:
                return rendered
            if last_error:
                print(f"Workday API failed for {company}; rendered board returned no eligible jobs: {last_error}")
            return rendered
        except Exception as rendered_error:
            if last_error:
                raise RuntimeError(
                    f"Workday API failed ({type(last_error).__name__}: {last_error}); "
                    f"rendered fallback failed ({type(rendered_error).__name__}: {rendered_error})"
                ) from rendered_error
            raise

    host, tenant, ep, first_payload = chosen
    if cogeco_media:
        PUBLIC_BOARD_ENUMERATION[company] = int(first_payload.get("total") or 0)
    out = []
    offset = 0
    payload = first_payload

    while True:
        if offset == 0:
            d = payload
        else:
            try:
                d = req(
                    "POST",
                    ep,
                    json={
                        "appliedFacets": {},
                        "limit": 20,
                        "offset": offset,
                        "searchText": search_text,
                    },
                    headers=headers,
                ).json()
            except Exception as page_error:
                if "429" not in str(page_error):
                    raise
                print(
                    f"Workday pagination rate-limited for {company}; "
                    "using rendered-board recovery"
                )
                recovered = workday_rendered(src)
                combined = {j.id: j for j in out}
                combined.update({j.id: j for j in recovered})
                return list(combined.values())

        posts = d.get("jobPostings") or []
        if not posts:
            if offset == 0 and company == "audacy":
                print("Audacy Workday API returned an empty page; trying the rendered board")
                rendered = workday_rendered(src)
                if rendered:
                    return rendered
            break

        for p in posts:
            ext = p.get("externalPath") or ""
            if not ext:
                continue

            # Workday list payloads already include postedOn. Reject stale
            # postings before the per-job detail request; large tenants can
            # otherwise exhaust the domain request cap on jobs MJR cannot use.
            list_pd = pdate(p.get("postedOn"))
            if list_pd and not live_board and (
                list_pd < CUTOFF
                or (TODAY - list_pd).days >= INTERNSHIP_LIFE_DAYS
            ):
                continue

            # Large Workday boards also expose locationsText in the listing
            # payload. Reject obvious international offices before spending a
            # detail request; MJR carries only US/Canada jobs.
            list_loc = clean(p.get("locationsText") or "")
            if re.search(
                r"\b(london|barcelona|berlin|tokyo|paris|madrid|amsterdam|"
                r"dublin|singapore|sydney|melbourne|munich|frankfurt|rome|"
                r"milan|lisbon|vienna|zurich|geneva|brussels|hong kong|"
                r"united kingdom|england|germany|spain|france|italy|japan|"
                r"australia|singapore|netherlands|ireland|switzerland)\b",
                list_loc.lower(),
            ):
                continue

            try:
                info = req(
                    "GET",
                    f"https://{host}/wday/cxs/{tenant}/{site}{ext}",
                ).json().get("jobPostingInfo", {})
            except Exception:
                continue

            pd = pdate(info.get("postedOn")) or list_pd
            if not pd or (pd < CUTOFF and not live_board):
                continue

            title = clean(info.get("title") or p.get("title"))
            desc = format_description(info.get("jobDescription"))
            loc = clean(info.get("location") or p.get("locationsText"))
            if cogeco_media:
                country_name = (info.get("country") or {}).get("descriptor")
                if not _cogeco_media_role(desc, "CA" if country_name == "Canada" else ""):
                    continue

            # Workday often supplies only a display location, with no country
            # code. Do not let a US-based employer cause obvious international
            # offices to be inferred as US jobs.
            loc_low = loc.lower()
            foreign_workday = re.search(
                r"\b(london|barcelona|berlin|tokyo|paris|madrid|amsterdam|"
                r"dublin|singapore|sydney|melbourne|munich|frankfurt|rome|"
                r"milan|lisbon|vienna|zurich|geneva|brussels|hong kong|"
                r"united kingdom|england|germany|spain|france|italy|japan|"
                r"australia|singapore|netherlands|ireland|switzerland)\b",
                loc_low,
            )
            if foreign_workday:
                continue

            url = info.get("externalUrl") or f"https://{host}/{site}{ext}"
            role_type = jobtype(title, info.get("timeType", ""))
            job_category = (
                "Internships" if role_type == "Internship"
                else category(title, desc, src["Industry"], src["Company"])
            )

            out.append(
                Job(
                    info.get("jobReqId") or hashlib.sha1(url.encode()).hexdigest()[:16],
                    title,
                    src["Company"],
                    desc,
                    pd,
                    role_type,
                    job_category,
                    url,
                    src["URL"],
                    src["URL"],
                    "",
                    normalize_work_arrangement(desc, loc),
                    loc,
                    "",
                    infer_country(loc, src["Company"], desc),
                )
            )

        offset += len(posts)
        if offset >= int(d.get("total") or offset):
            break

    return out

def lever(src):
    """Collect public Lever postings through the Lever API."""
    parts = [p for p in urlparse(src["URL"]).path.split("/") if p]
    board = parts[0] if parts else ""
    if not board:
        raise RuntimeError("Lever board missing")

    payload = req("GET", f"https://api.lever.co/v0/postings/{quote(board)}", params={"mode": "json"}).json()
    if not isinstance(payload, list):
        return []

    out, seen = [], set()
    for row in payload:
        if not isinstance(row, dict):
            continue
        created = row.get("createdAt")
        posted = None
        if isinstance(created, (int, float)) or str(created or "").isdigit():
            try:
                stamp = float(created)
                if stamp > 10_000_000_000:
                    stamp /= 1000
                posted = datetime.fromtimestamp(stamp, tz=ZoneInfo("UTC")).date()
            except (ValueError, OverflowError, OSError):
                posted = None
        if not posted:
            posted = pdate(created)
        if not posted or posted < CUTOFF:
            continue

        title = clean(row.get("text") or row.get("title") or "")
        if not title:
            continue
        categories = row.get("categories") if isinstance(row.get("categories"), dict) else {}
        location = clean(categories.get("location") or row.get("workplaceType") or row.get("location") or "")
        description = format_description(row.get("descriptionPlain") or row.get("description") or row.get("lists") or "")
        if len(strip_html(description)) < 100:
            continue
        job_url = clean(row.get("hostedUrl") or row.get("applyUrl") or "")
        if not job_url:
            continue
        jid = clean(str(row.get("id") or hashlib.sha1(job_url.encode()).hexdigest()[:16]))
        if jid in seen:
            continue
        seen.add(jid)
        details = " ".join(clean(str(categories.get(k) or "")) for k in ("team", "department", "commitment"))
        out.append(Job(jid, title, src["Company"], description, posted, jobtype(title, details), category(title, description, src["Industry"], src["Company"]), job_url, src["URL"], src["URL"], "", normalize_work_arrangement(description, location, title), location, "", infer_country(location, src["Company"], description)))
    return out

def greenhouse(src):
    parts = [p for p in urlparse(src["URL"]).path.split("/") if p]
    board = parts[0] if parts else ""

    if not board:
        raise RuntimeError("Greenhouse board missing")

    d = req(
        "GET",
        f"https://boards-api.greenhouse.io/v1/boards/{board}/jobs?content=true",
    ).json()

    rows = d.get("jobs", [])
    if not isinstance(rows, list):
        raise RuntimeError("Greenhouse jobs response was not a list")
    PUBLIC_BOARD_ENUMERATION[clean(src["Company"]).lower()] = len(rows)

    out = []

    for p in rows:
        pd = pdate(p.get("created_at")) or pdate(p.get("updated_at"))
        if not pd:
            continue
        if (
            pd < CUTOFF
            and clean(src["Company"]).casefold() not in LIVE_JOB_BOARD_COMPANIES
        ):
            continue

        title = clean(p.get("title"))
        desc = format_description(p.get("content"))
        loc = clean((p.get("location") or {}).get("name"))
        url = p.get("absolute_url")

        # Greenhouse returns a display location string rather than separate
        # JBoard city/state fields. Preserve station/market labels such as
        # "WFAA-TV Dallas" as city text, but split conventional
        # "Charlotte, North Carolina, United States" locations cleanly.
        city, state, country = "", "", infer_country(loc, src["Company"], desc)
        # Keep this global ad-tech board within MJR's US/Canada footprint.
        if src["Company"] == "The Trade Desk" and country not in {"US", "CA"}:
            continue
        loc_parts = [clean(x) for x in loc.split(",") if clean(x)]
        if len(loc_parts) >= 2:
            city = loc_parts[0]
            state = loc_parts[1]
            if len(loc_parts) >= 3:
                ctry = loc_parts[-1].upper()
                if ctry in {"UNITED STATES", "UNITED STATES OF AMERICA", "USA", "US"}:
                    country = "US"
                elif ctry in {"CANADA", "CA"}:
                    country = "CA"
        else:
            city = loc

        out.append(
            Job(
                str(p.get("id")),
                title,
                src["Company"],
                desc,
                pd,
                jobtype(title),
                category(
                    title,
                    desc,
                    src["Industry"],
                    src["Company"],
                ),
                url,
                src["URL"],
                src["URL"],
                "",
                normalize_work_arrangement(desc, loc),
                city,
                state,
                country,
            )
        )

    return out





def lever(src):
    """Read published jobs from Lever's public postings API."""
    source_url = clean(src.get("URL", ""))
    parsed = urlparse(source_url)
    parts = [p for p in parsed.path.split("/") if p]
    # Lever board slugs are usually lowercase, but Complex exposes a case-sensitive board.
    site = (parts[0] if parts and parts[0].lower() == "complex" else parts[0].lower()) if parts else ""
    if not site:
        raise RuntimeError("Lever site missing")

    api_host = "api.eu.lever.co" if parsed.netloc.lower().startswith("jobs.eu.") else "api.lever.co"
    endpoint = f"https://{api_host}/v0/postings/{site}"
    out = []
    skip = 0
    page_size = 100

    while True:
        response = req(
            "GET",
            endpoint,
            params={"mode": "json", "limit": str(page_size), "skip": str(skip)},
        )
        rows = response.json()
        if not isinstance(rows, list):
            raise RuntimeError("Lever postings API returned a non-list response")

        for row in rows:
            title = clean(row.get("text") or row.get("title") or "")
            categories = row.get("categories") or {}
            location = clean(categories.get("location") or "")
            all_locations = categories.get("allLocations") or []
            if not location and all_locations:
                location = clean(", ".join(
                    clean(x.get("name") if isinstance(x, dict) else x)
                    for x in all_locations
                    if clean(x.get("name") if isinstance(x, dict) else x)
                ))

            description_html = row.get("description") or ""
            if not description_html:
                pieces = [row.get("opening") or "", row.get("descriptionBody") or ""]
                for block in row.get("lists") or []:
                    heading = clean(block.get("text") or "")
                    content = block.get("content") or ""
                    if heading:
                        pieces.append(f"<h3>{html.escape(heading)}</h3>")
                    if content:
                        pieces.append(f"<ul>{content}</ul>" if "<li" in content.lower() else content)
                if row.get("additional"):
                    pieces.append(row["additional"])
                description_html = "".join(pieces)

            description = format_description(description_html)
            if len(strip_html(description)) < 200:
                continue

            raw_date = row.get("createdAt") or row.get("created_at")
            posted = None
            if raw_date:
                try:
                    numeric = float(raw_date)
                    if numeric > 100000000000:
                        numeric /= 1000.0
                    posted = datetime.fromtimestamp(numeric, tz=ZoneInfo("UTC")).date()
                except (TypeError, ValueError, OSError, OverflowError):
                    posted = pdate(raw_date)
            # Lever's documented public API omits posting dates. A job that
            # remains published in this endpoint is treated as currently open.
            if not posted:
                posted = TODAY
            if posted < CUTOFF:
                continue

            url = clean(row.get("hostedUrl") or row.get("applyUrl") or "")
            if not url:
                continue

            city, state = "", ""
            loc_parts = [clean(x) for x in location.split(",") if clean(x)]
            if len(loc_parts) >= 2:
                city, state = loc_parts[0], loc_parts[1]
            else:
                city = location

            country = clean(row.get("country") or "").upper()
            if country not in {"US", "CA"}:
                country = infer_country(location, src["Company"], description)

            out.append(
                Job(
                    str(row.get("id") or hashlib.sha1(url.encode()).hexdigest()[:16]),
                    title,
                    src["Company"],
                    description,
                    posted,
                    jobtype(title, description),
                    category(title, description, src["Industry"], src["Company"]),
                    url,
                    source_url,
                    source_url,
                    "",
                    normalize_work_arrangement(
                        description, location, title=title, current=""
                    ),
                    city,
                    state,
                    country,
                )
            )

        skip += len(rows)
        if len(rows) < page_size:
            break

    return out


def _deep_values(obj, keys):
    """Yield values for matching dict keys anywhere in a JSON-like object."""
    wanted = {k.lower() for k in keys}
    stack = [obj]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            for k, v in cur.items():
                if str(k).lower() in wanted:
                    yield v
                if isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            stack.extend(cur)


def _first_deep(obj, keys, default=""):
    for v in _deep_values(obj, keys):
        if v not in (None, "", [], {}):
            if isinstance(v, dict):
                # ADP frequently wraps text in codeValue/shortName/longName.
                for k in ("longName", "shortName", "codeValue", "name", "value"):
                    if v.get(k) not in (None, ""):
                        return v.get(k)
            if not isinstance(v, (dict, list)):
                return v
    return default


def _adp_location(obj):
    """Best-effort public ADP location extraction."""
    locs = []
    for v in _deep_values(obj, {"requisitionLocations", "locations", "jobLocations"}):
        if not isinstance(v, list):
            continue
        for loc in v:
            if not isinstance(loc, dict):
                continue
            parts = []
            # Common ADP public API structures include nameCode and address.
            nc = loc.get("nameCode")
            if isinstance(nc, dict):
                parts.append(clean(nc.get("longName") or nc.get("shortName") or nc.get("codeValue") or ""))
            elif nc:
                parts.append(clean(str(nc)))
            for k in ("name", "locationName", "shortName"):
                if loc.get(k):
                    parts.append(clean(str(loc[k])))
            addr = loc.get("address") or loc.get("physicalAddress")
            if isinstance(addr, dict):
                for k in ("cityName", "city", "stateProvinceName", "stateProvinceCode", "countryName", "countryCode"):
                    if addr.get(k):
                        val = addr[k]
                        if isinstance(val, dict):
                            val = val.get("codeValue") or val.get("shortName") or val.get("longName") or ""
                        parts.append(clean(str(val)))
            text = ", ".join(dict.fromkeys(x for x in parts if x))
            if text:
                locs.append(text)
    if locs:
        return " / ".join(dict.fromkeys(locs))

    # Some ADP tenants put the address directly on a nested object instead of
    # under requisitionLocations. Walk nested dictionaries and recover only
    # explicit city/state/country fields supplied by ADP.
    found = []
    def walk(v):
        if isinstance(v, dict):
            city = clean(str(v.get("cityName") or v.get("city") or ""))
            region = v.get("stateProvinceCode") or v.get("stateProvinceName") or v.get("state") or ""
            country = v.get("countryCode") or v.get("countryName") or v.get("country") or ""
            def scalar(x):
                if isinstance(x, dict):
                    return clean(str(x.get("codeValue") or x.get("shortName") or x.get("longName") or ""))
                return clean(str(x or ""))
            region = scalar(region)
            country = scalar(country)
            if city:
                value = ", ".join(x for x in [city, region, country] if x)
                if value:
                    found.append(value)
            for child in v.values():
                walk(child)
        elif isinstance(v, list):
            for child in v:
                walk(child)
    walk(obj)
    if found:
        return " / ".join(dict.fromkeys(found))

    # Final scalar fallbacks used by some public career-center payload variants.
    val = _first_deep(obj, {
        "location", "locationName", "workLocation", "requisitionLocation",
        "formattedAddress", "addressLineOne"
    }, "")
    if isinstance(val, dict):
        for k in ("longName", "shortName", "codeValue", "name"):
            if val.get(k):
                return clean(str(val[k]))
        return ""
    return clean(str(val))


def _adp_description(obj):
    candidates = []
    for v in _deep_values(obj, {
        "requisitionDescription", "jobDescription", "description",
        "requisitionDescriptionText", "jobDescriptionText",
        "postingDescription", "externalDescription"
    }):
        if isinstance(v, str):
            t = format_description(v)
            if t:
                candidates.append(t)
        elif isinstance(v, dict):
            for k in ("longName", "shortName", "codeValue", "text", "value"):
                if isinstance(v.get(k), str):
                    t = format_description(v[k])
                    if t:
                        candidates.append(t)
    return max(candidates, key=lambda x: len(strip_html(x)), default="")


def _adp_apply_url(src_url, job_id, detail=None):
    """Create a public ADP job-specific career-center URL without inventing a host."""
    u = urlparse(src_url)
    q = parse_qs(u.query, keep_blank_values=True)
    q["jobId"] = [str(job_id)]
    # Keep the external career-center identity already supplied by the employer.
    q.setdefault("ccId", ["19000101_000001"])
    q.setdefault("lang", ["en_US"])
    q.setdefault("type", ["JS"])

    # Some ADP payloads expose a job-worker/career-center posting id. Preserve it
    # when available because ADP often emits it as jwId on canonical detail URLs.
    if detail:
        jw = _first_deep(detail, {"jwId", "jobWorkerID", "jobWorkerId", "jobPostingID", "jobPostingId"}, "")
        if jw:
            q["jwId"] = [str(jw)]

    query = urlencode([(k, x) for k, vals in q.items() for x in vals])
    # Always point at ADP's public recruitment shell for the same tenant path.
    path = u.path
    if "/mdf/recruitment/" not in path:
        path = "/mascsr/default/mdf/recruitment/recruitment.html"
    return urlunparse((u.scheme or "https", u.netloc or "workforcenow.adp.com", path, "", query, ""))



def _split_adp_location(value):
    """Split an explicit ADP location string into city/state/country fields."""
    raw = clean(value)
    if not raw:
        return "", "", ""
    # Multiple locations remain a display string; do not guess a single city.
    if " / " in raw:
        return raw, "", infer_country(raw, "", "")
    parts = [clean(x) for x in raw.split(",") if clean(x)]
    city = parts[0] if parts else ""
    state = parts[1] if len(parts) > 1 else ""
    country = parts[2] if len(parts) > 2 else ""
    if country.upper() in {"USA", "UNITED STATES", "UNITED STATES OF AMERICA"}:
        country = "US"
    elif country.upper() == "CANADA":
        country = "CA"
    if not country:
        country = infer_country(raw, "", "")
    return city, state, country


def adp(src):
    """Dedicated ADP Workforce Now public career-center collector.

    ADP's public recruitment UI is JavaScript-rendered, but the career center
    exposes public staffing/v1/job-requisitions endpoints keyed by the `cid`
    already present in employer career URLs. This collector enumerates those
    requisitions, fetches details, and emits job-specific public apply URLs.
    """
    u = urlparse(src["URL"])
    qs = parse_qs(u.query)
    cid = clean((qs.get("cid") or qs.get("c") or [""])[0])
    if not cid:
        # myjobs.adp.com and branded ADP pages occasionally carry the career
        # center id in initial application state rather than the URL.
        landing = req("GET", src["URL"])
        text = html.unescape(landing.text or "").replace("\\/", "/")
        m = re.search(r'(?i)["\']?cid["\']?\s*[:=]\s*["\']([0-9a-f-]{20,})', text)
        if not m:
            m = re.search(r'(?i)[?&]cid=([0-9a-f-]{20,})', text)
        if m:
            cid = m.group(1)
    if not cid:
        # Newer branded ADP CX sites such as Hubbard use
        # myjobs.adp.com/{tenant}/cx/job-listing and do not expose a Workforce
        # Now `cid`. Use strict public-page discovery rather than treating the
        # employer as a crawler error.
        if "myjobs.adp.com" in u.netloc.lower():
            return generic(src)
        raise RuntimeError("ADP career-center cid not inferable")

    # Workforce Now public endpoint. The endpoint is public and distinct from
    # ADP's authenticated developer APIs used for internal HR integrations.
    api_host = "https://workforcenow.adp.com"
    base = api_host + "/mascsr/default/careercenter/public/events/staffing/v1/job-requisitions"
    out = []
    skip = 1
    top = 20
    seen_ids = set()

    while skip <= 5000:
        payload = req("GET", base, params={"cid": cid, "$skip": skip, "$top": top}).json()
        posts = payload.get("jobRequisitions") or payload.get("requisitions") or []
        if not posts:
            break

        new_count = 0
        for p in posts:
            if not isinstance(p, dict):
                continue
            jid = clean(str(p.get("itemID") or p.get("jobId") or p.get("clientRequisitionID") or ""))
            if not jid or jid in seen_ids:
                continue
            seen_ids.add(jid)
            new_count += 1

            pd = pdate(p.get("postDate") or p.get("postingDate") or p.get("datePosted") or _first_deep(p, {"postDate", "postingDate", "datePosted"}, ""))
            # Fetching old details is unnecessary and materially slows the feed.
            if pd and pd < CUTOFF and clean(src.get("Company", "")).casefold() not in LIVE_JOB_BOARD_COMPANIES:
                continue

            try:
                detail = req("GET", f"{base}/{jid}", params={"cid": cid}).json()
            except Exception:
                detail = p

            pd = pd or pdate(_first_deep(detail, {"postDate", "postingDate", "datePosted", "postedDate"}, ""))
            if not pd or (pd < CUTOFF and clean(src.get("Company", "")).casefold() not in LIVE_JOB_BOARD_COMPANIES):
                continue

            title = clean(str(
                p.get("requisitionTitle")
                or p.get("title")
                or _first_deep(detail, {"requisitionTitle", "jobTitle", "title"}, "")
            ))
            if not title:
                continue

            desc = _adp_description(detail)
            if len(desc) < 200:
                # Some detail variants keep the richer text in the list payload.
                desc = max(desc, _adp_description(p), key=len)
            if len(desc) < 200:
                continue

            loc = _adp_location(detail) or _adp_location(p)
            city, state, country = _split_adp_location(loc)
            work_level = clean(str(
                _first_deep(detail, {"workLevelCode", "employmentType", "workerType", "timeType"}, "")
                or _first_deep(p, {"workLevelCode", "employmentType", "workerType", "timeType"}, "")
            ))
            url = _adp_apply_url(src["URL"], jid, detail)

            out.append(Job(
                jid,
                title,
                src["Company"],
                desc,
                pd,
                jobtype(title, work_level),
                category(title, desc, src["Industry"], src["Company"]),
                url,
                src["URL"],
                src["URL"],
                "",
                normalize_work_arrangement(desc, loc),
                city,
                state,
                country or infer_country(loc, src["Company"], desc),
            ))

        total = payload.get("meta", {}).get("totalNumber") if isinstance(payload.get("meta"), dict) else None
        if total is not None:
            try:
                if skip - 1 + len(posts) >= int(total):
                    break
            except Exception:
                pass
        if len(posts) < top or new_count == 0:
            break
        skip += len(posts)

    return out


def _paylocity_board_guid(src_url):
    """Infer the Paylocity public job-feed GUID from a board/detail URL."""
    m = re.search(
        r"(?i)/recruiting/jobs/(?:all|list)/([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})(?:/|$)",
        src_url,
    )
    if m:
        return m.group(1)

    # Some master rows point at a single Details page. Paylocity commonly
    # exposes the parent All/List board URL in the rendered HTML or script state.
    landing = req("GET", src_url)
    raw = html.unescape(landing.text or "").replace("\\/", "/")
    patterns = [
        r"(?i)/recruiting/jobs/(?:all|list)/([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})(?:/|[?\"'])",
        r"(?i)[\"'](?:guid|jobFeedGuid|jobBoardGuid|careerSiteGuid)[\"']\s*[:=]\s*[\"']([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})",
    ]
    for pat in patterns:
        m = re.search(pat, raw)
        if m:
            return m.group(1)
    return ""


def _paylocity_jobtype(title, item):
    vals = item.get("jobTypesArray") or item.get("JobTypesArray") or []
    if isinstance(vals, str):
        vals = [vals]
    joined = " ".join(str(x) for x in vals if x)
    joined += " " + clean(str(item.get("jobTypes") or item.get("JobTypes") or ""))
    return jobtype(title, joined)


def _paylocity_detail_job(src, detail_url, posted_date=None):
    """Parse one public Paylocity Details page into an MJR Job."""
    r = req("GET", detail_url)
    soup = BeautifulSoup(r.text, "html.parser")
    txt = clean(soup.get_text(" "))

    # Paylocity detail URLs contain the stable numeric requisition ID.
    m_id = re.search(r"(?i)/Jobs/Details/(\d+)(?:/|$)", detail_url)
    jid = m_id.group(1) if m_id else hashlib.sha1(detail_url.encode()).hexdigest()[:16]

    # Prefer headings, then URL slug as a last resort.
    headings = [clean(h.get_text(" ")) for tag in ("h1", "h2", "h3") for h in soup.find_all(tag) if not h.find_parent("noscript")]
    headings = [h for h in headings if h and h.lower() not in {"apply", "description", "requirements", "job type"}]
    title = ""
    marker = re.search(r"window\.pageData\s*=\s*", r.text)
    if marker:
        try:
            data, _ = json.JSONDecoder().raw_decode(r.text[marker.end():])
            if isinstance(data, dict):
                title = clean(data.get("jobTitle"))
        except (ValueError, TypeError):
            pass
    company_norm = re.sub(r"[^a-z0-9]+", " ", src["Company"].lower()).strip()
    for h in headings:
        if title:
            break
        h_norm = re.sub(r"[^a-z0-9]+", " ", h.lower()).strip()
        # Skip obvious employer/location headings. Prefer the job-title heading.
        if (company_norm and (company_norm in h_norm or h_norm in company_norm)):
            continue
        if h_norm in {"apply", "description", "requirements", "job type"}:
            continue
        if len(h) <= 180:
            title = h
            break
    if not title:
        parts = [p for p in urlparse(detail_url).path.split("/") if p]
        if parts:
            title = clean(parts[-1].replace("-", " "))
    if not title:
        return None

    # Job-posting date is most reliable on the board listing. If a direct
    # Details source is used, accept an explicit date from the detail page.
    pd = posted_date
    if not pd:
        m = re.search(
            r"(?i)(?:post(?:ed)?\s*date|date\s*posted|posted)\s*[:\-]?\s*"
            r"([A-Za-z]+\s+\d{1,2},\s+20\d{2}|\d{1,2}/\d{1,2}/20\d{2})",
            txt,
        )
        pd = pdate(m.group(1)) if m else None
    if not pd or pd < CUTOFF:
        return None

    # Prefer a semantic main/article container. Paylocity pages expose the
    # description and requirements in ordinary rendered HTML.
    main = soup.select_one(".job-preview-details") or soup.find("main") or soup.find("article") or soup
    content = BeautifulSoup(str(main), "html.parser")
    for node in content.select("script, noscript, .mobile-apply-btn, .apply-link-marker"):
        node.decompose()
    desc = format_description(str(content))
    if len(strip_html(desc)) < 200:
        return None

    # Location commonly sits near the title and is also visible in page text.
    city = state = ""
    loc = ""
    loc_match = None
    for piece in soup.stripped_strings:
        piece = clean(piece)
        mloc = re.fullmatch(
            r"([A-Z][A-Za-z.'-]*(?:\s+[A-Z][A-Za-z.'-]*){0,3}),\s*([A-Z]{2})",
            piece,
        )
        if mloc:
            loc_match = mloc
            break
    if loc_match:
        city, state = clean(loc_match.group(1)), loc_match.group(2)
        loc = f"{city}, {state}"

    jt_text = ""
    jt_match = re.search(
        r"(?i)job\s*type\s*(?:[:\-])?\s*"
        r"(full[- ]?time|part[- ]?time|internship|temporary|contract)",
        txt,
    )
    if jt_match:
        jt_text = jt_match.group(1)

    return Job(
        jid,
        title,
        src["Company"],
        desc,
        pd,
        jobtype(title, jt_text),
        category(title, desc, src["Industry"], src["Company"]),
        detail_url,
        src["URL"],
        src["URL"],
        "",
        normalize_work_arrangement(desc, loc),
        city or loc,
        state,
        infer_country(loc, src["Company"], desc),
    )


PUBLIC_BOARD_ENUMERATION = {}


def _paylocity_board_jobs(src, start_url=None):
    """Enumerate published jobs from Paylocity's public rendered board.

    The public All/List board exposes job detail links and posted dates even
    when the optional Job Feed API key is not available to us.
    """
    start_url = start_url or src["URL"]
    r = req("GET", start_url)
    soup = BeautifulSoup(r.text, "html.parser")

    # Current React boards embed their full listing inventory before rendering
    # anchors. Read the employer's JSON instead of waiting for browser DOM links.
    marker = re.search(r"window\.pageData\s*=\s*", r.text)
    if marker:
        try:
            data, _ = json.JSONDecoder().raw_decode(r.text[marker.end():])
        except (ValueError, TypeError):
            data = None
        if isinstance(data, dict) and isinstance(data.get("Jobs"), list):
            rows = [row for row in data["Jobs"] if isinstance(row, dict) and row.get("IsInternal") is False]
            candidates = {}
            for row in rows:
                identifier = str(row.get("JobId") or "")
                posted = pdate(row.get("PublishedDate"))
                title = clean(row.get("JobTitle"))
                location = row.get("JobLocation") or {}
                country = clean(location.get("Country")).upper()
                if (
                    not identifier.isdigit() or not title or not posted
                    or not job_is_fresh_date(posted, jobtype(title), src["Company"])
                    or country not in {"US", "USA", "CA", "CAN", "CANADA"}
                ):
                    continue
                candidates[identifier] = (posted, row)
            out = []
            for identifier, (posted, row) in candidates.items():
                url = f"https://recruiting.paylocity.com/recruiting/jobs/Details/{identifier}"
                job = _paylocity_detail_job(src, url, posted)
                if not job:
                    raise RuntimeError(f"Paylocity fresh detail could not be validated: {identifier}")
                if job.title != clean(row.get("JobTitle")):
                    raise RuntimeError(f"Paylocity listing/detail title mismatch: {identifier}")
                location = row.get("JobLocation") or {}
                job.city = clean(location.get("City")) or job.city
                job.state = clean(location.get("State")) or job.state
                job.country = "CA" if clean(location.get("Country")).upper() in {"CA", "CAN", "CANADA"} else "US"
                if row.get("IsRemote") is True:
                    job.work_arrangement = "Remote"
                if job.jobtype == "Internship":
                    job.category = "Internships"
                out.append(job)
            PUBLIC_BOARD_ENUMERATION[clean(src["Company"]).lower()] = len(rows)
            print(f"Paylocity embedded {src['Company']}: enumerated={len(rows)} eligible={len(out)}")
            return out

    # If the configured source is one Details page (Hope Media currently is),
    # follow Paylocity's "View All Jobs"/List/All link first.
    if re.search(r"(?i)/Jobs/Details/\d+", start_url):
        board_url = ""
        for a in soup.find_all("a", href=True):
            h = urljoin(start_url, a["href"])
            label = clean(a.get_text(" ")).lower()
            if re.search(r"(?i)/recruiting/jobs/(?:all|list)/", h) or "view all jobs" in label:
                board_url = h
                break
        if board_url:
            r = req("GET", board_url)
            soup = BeautifulSoup(r.text, "html.parser")
            start_url = board_url

    candidates = {}
    date_re = re.compile(r"\b(\d{1,2}/\d{1,2}/20\d{2})\b")

    for a in soup.find_all("a", href=True):
        h = urljoin(start_url, a["href"])
        if not re.search(r"(?i)/recruiting/jobs/details/\d+", h):
            continue

        # Locate the smallest nearby container that includes the board's posted
        # date. This pairs each detail URL with its listing date.
        pd = None
        node = a
        for _ in range(7):
            node = getattr(node, "parent", None)
            if node is None:
                break
            chunk = clean(node.get_text(" "))
            dm = date_re.search(chunk)
            if dm:
                pd = pdate(dm.group(1))
                break

        # Avoid pulling old jobs when the board provides a date.
        if pd and pd < CUTOFF:
            continue
        candidates[h] = pd

    # Script/application state sometimes contains detail URLs even when links
    # are dynamically inserted. Add those as candidates too.
    raw = html.unescape(r.text or "").replace("\\/", "/")
    for m in re.finditer(
        r'https?://recruiting\.paylocity\.com/recruiting/jobs/details/\d+/[^"\'<>\s]+',
        raw,
        re.I,
    ):
        candidates.setdefault(m.group(0).rstrip(".,;)"), None)

    out = []
    for detail_url, pd in list(candidates.items())[:500]:
        try:
            j = _paylocity_detail_job(src, detail_url, pd)
            if j:
                out.append(j)
        except Exception:
            continue

    # Direct Details source with no discoverable board: at least parse that job.
    if not out and re.search(r"(?i)/Jobs/Details/\d+", src["URL"]):
        try:
            j = _paylocity_detail_job(src, src["URL"], None)
            if j:
                out.append(j)
        except Exception:
            pass

    return out


def paylocity(src):
    """Paylocity collector: feed when available, rendered public board fallback."""
    guid = _paylocity_board_guid(src["URL"])
    feed_posts = []

    # The documented Job Feed requires a GUID API key. Some public board GUIDs
    # happen to work, others do not, so treat the feed as an optimization only.
    if guid:
        endpoints = [
            f"https://recruiting.paylocity.com/recruiting/v2/api/feed/jobs/{guid}",
            f"https://recruiting.paylocity.com/recruiting/api/feed/jobs/{guid}",
        ]
        for endpoint in endpoints:
            try:
                r = req("GET", endpoint, headers={"Accept": "application/json"})
                payload = r.json()
                if isinstance(payload, dict):
                    feed_posts = payload.get("jobs") or payload.get("Jobs") or []
                elif isinstance(payload, list):
                    feed_posts = payload
                if feed_posts:
                    break
            except Exception:
                continue

    out = []
    for p in feed_posts:
        if not isinstance(p, dict):
            continue
        pd = pdate(p.get("publishedDate") or p.get("PublishedDate") or p.get("createdUtc") or p.get("CreatedUtc"))
        if not pd or pd < CUTOFF:
            continue
        jid = clean(str(p.get("jobId") or p.get("JobId") or ""))
        title = clean(str(p.get("title") or p.get("Title") or ""))
        if not jid or not title:
            continue
        desc = format_description(str(p.get("description") or p.get("Description") or ""))
        requirements = format_description(str(p.get("requirements") or p.get("Requirements") or ""))
        if requirements and strip_html(requirements).lower() not in strip_html(desc).lower():
            desc = (desc + "<h3>Requirements</h3>" + requirements).strip()
        if len(desc) < 200:
            continue
        jl = p.get("jobLocation") or p.get("JobLocation") or {}
        if not isinstance(jl, dict):
            jl = {}
        city = clean(str(jl.get("city") or jl.get("City") or ""))
        state = clean(str(jl.get("state") or jl.get("State") or ""))
        loc_name = clean(str(jl.get("locationDisplayName") or jl.get("LocationDisplayName") or jl.get("name") or jl.get("Name") or ""))
        loc = ", ".join(x for x in [city, state] if x) or loc_name
        detail_url = clean(str(p.get("displayUrl") or p.get("DisplayUrl") or ""))
        apply_url = clean(str(p.get("applyUrl") or p.get("ApplyUrl") or ""))
        url = detail_url or apply_url
        if not url:
            continue
        out.append(Job(
            jid, title, src["Company"], desc, pd, _paylocity_jobtype(title, p),
            category(title, desc, src["Industry"], src["Company"]), url,
            src["URL"], src["URL"], "", normalize_work_arrangement(desc, loc),
            city or loc, state, infer_country(loc, src["Company"], desc),
        ))

    if out:
        return out
    return _paylocity_board_jobs(src)


def _dayforce_candidates(src_url):
    """Infer Dayforce tenant/company identifiers and career-site board code."""
    u = urlparse(src_url)
    host = (u.netloc or "").lower()
    parts = [p for p in u.path.split("/") if p]

    tenants = []
    board = ""

    # Legacy tenant hosts such as can241.dayforcehcm.com are often the API
    # CompanyName even when the public career-site path contains another slug.
    if host.endswith(".dayforcehcm.com"):
        sub = host.split(".")[0]
        if sub not in {"www", "jobs", "careers"}:
            tenants.append(sub)

    # New career URLs normally look like:
    # /en-US/<tenant>/<board> or /<tenant>/<board>
    locale_re = re.compile(r"^[a-z]{2}-[A-Z]{2}$")
    for i, part in enumerate(parts):
        if locale_re.match(part) and i + 1 < len(parts):
            tenants.append(parts[i + 1])
            if i + 2 < len(parts) and parts[i + 2].lower() != "site":
                board = parts[i + 2]
            break

    # Older CandidatePortal form:
    # /CandidatePortal/en-US/<tenant>/Site/<board>
    for i, part in enumerate(parts):
        if part.lower() == "candidateportal" and i + 2 < len(parts):
            maybe_locale = parts[i + 1]
            if locale_re.match(maybe_locale) and i + 2 < len(parts):
                tenants.append(parts[i + 2])
        if part.lower() == "site" and i + 1 < len(parts):
            board = parts[i + 1]

    # Common current form without a locale prefix.
    if not tenants and len(parts) >= 2:
        if parts[0].lower() not in {"candidateportal", "en-us", "fr-ca"}:
            tenants.append(parts[0])
            board = board or parts[1]

    # Board code can usually be read from the last path segment.
    if not board and parts:
        tail = parts[-1]
        if tail.lower() not in {"candidateportal", "jobs", "site"}:
            board = tail

    ded = []
    for t in tenants:
        t = clean(t)
        if t and t.lower() not in {x.lower() for x in ded}:
            ded.append(t)
    return ded, clean(board)


def _dayforce_payload_rows(r):
    """Parse Dayforce JobFeeds JSON or XML response into dictionaries."""
    ctype = (r.headers.get("Content-Type") or "").lower()
    text = r.text or ""

    if "json" in ctype or text.lstrip().startswith(("[", "{")):
        data = r.json()
        if isinstance(data, list):
            return [x for x in data if isinstance(x, dict)]
        if isinstance(data, dict):
            for key in ("JobPostings", "jobPostings", "Jobs", "jobs", "Items", "items"):
                v = data.get(key)
                if isinstance(v, list):
                    return [x for x in v if isinstance(x, dict)]
            return [data] if data else []

    rows = []
    try:
        root = ET.fromstring(text)
    except Exception:
        return rows

    # Dayforce XML feeds have historically used JobPosting elements, with or
    # without namespaces. Convert each element's direct children to a dict.
    for elem in root.iter():
        tag = elem.tag.split("}")[-1].lower()
        if tag not in {"jobposting", "job", "item"}:
            continue
        row = {}
        for child in list(elem):
            k = child.tag.split("}")[-1]
            row[k] = "".join(child.itertext()).strip()
        if row:
            rows.append(row)
    return rows


def _dayforce_get(d, *names):
    if not isinstance(d, dict):
        return ""
    lower = {str(k).lower(): v for k, v in d.items()}
    for n in names:
        v = lower.get(n.lower())
        if v not in (None, ""):
            return v
    return ""


def _dayforce_jobtype(title, item):
    raw = clean(str(_dayforce_get(
        item, "EmploymentIndicator", "EmploymentType", "JobType", "PayClass", "PayType"
    )))
    s = f" {title} {raw} ".lower()
    if "intern" in s:
        return "Internship"
    if re.search(r"\bpart[- ]?time\b", s):
        return "Part Time"
    if re.search(r"\b(temp|temporary|seasonal)\b", s):
        return "Temporary"
    if re.search(r"\b(contract|contractor)\b", s):
        return "Contract"
    return "Full Time"


def _dayforce_modern_rendered(src):
    """Enumerate a modern jobs.dayforcehcm.com board through its own UI.

    Modern Dayforce boards use a CSRF-protected internal search request. Rather
    than guessing tokens/endpoints or probing posting IDs, render the public
    board briefly and capture job links exposed by the DOM and network traffic.
    Individual posting pages are then parsed through the existing strict
    JobPosting/detail parser. The browser work is bounded to keep full crawls
    predictable.
    """
    if sync_playwright is None:
        return []

    start = src["URL"]
    u = urlparse(start)
    if u.netloc.lower() != "jobs.dayforcehcm.com":
        return []

    parts = [p for p in u.path.split("/") if p]
    locale_re = re.compile(r"^[a-z]{2}-[A-Z]{2}$")
    if parts and locale_re.match(parts[0]):
        namespace = parts[1] if len(parts) > 1 else ""
        board = parts[2] if len(parts) > 2 else "CANDIDATEPORTAL"
    else:
        namespace = parts[0] if parts else ""
        board = parts[1] if len(parts) > 1 else "CANDIDATEPORTAL"
    if not namespace:
        return []

    detail_urls = set()
    response_texts = []
    search_payloads = []

    try:
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True)
            page = browser.new_page(viewport={"width": 1365, "height": 900})

            def capture_response(resp):
                try:
                    low = resp.url.lower()
                    if "/jobposting/search" in low:
                        txt = resp.text()
                        if txt:
                            response_texts.append(txt[:5000000])
                            try:
                                search_payloads.append(json.loads(txt))
                            except Exception:
                                pass
                    elif "/jobs/" in low:
                        txt = resp.text()
                        if txt:
                            response_texts.append(txt[:5000000])
                except Exception:
                    pass

            page.on("response", capture_response)
            page.goto(start, wait_until="domcontentloaded", timeout=45000)
            page.wait_for_timeout(5000)

            # Trigger lazy loading without unbounded scrolling.
            for _ in range(8):
                page.mouse.wheel(0, 1800)
                page.wait_for_timeout(600)

            for a in page.locator("a[href]").all():
                try:
                    href = a.get_attribute("href") or ""
                except Exception:
                    continue
                if re.search(r"/jobs/\d+", href, re.I):
                    detail_urls.add(urljoin(page.url, href).split("#", 1)[0])

            html_now = page.content()
            response_texts.append(html_now[:5000000])
            browser.close()
    except Exception as e:
        print(f"Modern Dayforce render unavailable for {src['Company']}: {type(e).__name__}: {clean(str(e))[:160]}")
        return []

    # Modern Dayforce search JSON commonly returns posting identifiers rather
    # than fully-qualified detail URLs. Walk the captured first-party response
    # and recover only IDs attached to job/posting/requisition-shaped keys.
    def walk_search(value, parent_key=""):
        if isinstance(value, dict):
            for k, v in value.items():
                kl = str(k).lower()
                if (
                    isinstance(v, (str, int))
                    and re.fullmatch(r"\d{3,12}", str(v))
                    and any(token in kl for token in (
                        "jobposting", "postingid", "jobid", "requisitionid",
                        "requisitionnumber", "referenceid"
                    ))
                ):
                    detail_urls.add(
                        f"https://jobs.dayforcehcm.com/en-US/{namespace}/{board}/jobs/{v}"
                    )
                walk_search(v, kl)
        elif isinstance(value, list):
            for child in value:
                walk_search(child, parent_key)

    for payload in search_payloads:
        walk_search(payload)

    # Search responses and Next/React state can contain job URLs that are not
    # currently visible in the first DOM viewport.
    for raw in response_texts:
        raw = html.unescape(raw or "").replace("\\/", "/")
        for m in re.finditer(
            rf'(?:https?://jobs\.dayforcehcm\.com)?(?:/[a-z]{{2}}-[A-Z]{{2}})?/{re.escape(namespace)}/{re.escape(board)}/+jobs/(\d+)',
            raw,
            re.I,
        ):
            jid = m.group(1)
            detail_urls.add(
                f"https://jobs.dayforcehcm.com/en-US/{namespace}/{board}/jobs/{jid}"
            )

    out = []
    seen_ids = set()
    from concurrent.futures import ThreadPoolExecutor, as_completed

    def fetch_one(url):
        try:
            rr = _req_raw("GET", url, timeout=10, tries=2)
            final = str(getattr(rr, "url", "") or url)
            j = _job_from_detail(src, final, rr.text)
            if not j:
                j = _direct_board_job(src, final, rr.text)
            return j
        except Exception:
            return None

    # Current board discovery only; never scan guessed numeric IDs.
    with ThreadPoolExecutor(max_workers=10) as pool:
        futures = [pool.submit(fetch_one, u) for u in sorted(detail_urls)[:700]]
        for fut in as_completed(futures):
            try:
                j = fut.result()
            except Exception:
                j = None
            if j and j.id not in seen_ids:
                seen_ids.add(j.id)
                out.append(j)

    print(
        f"Modern Dayforce rendered {src['Company']}: "
        f"search_payloads={len(search_payloads)} "
        f"details={len(detail_urls)} parsed={len(out)}"
    )
    return out


def dayforce_public_search(src):
    """Read the anonymous search API used by modern Dayforce career boards."""
    parsed = urlparse(src["URL"])
    parts = [part for part in parsed.path.split("/") if part]
    if len(parts) < 3:
        raise RuntimeError("Modern Dayforce namespace/board not inferable")
    culture, namespace, board = parts[:3]
    origin = f"https://{parsed.netloc}"
    token = req("GET", origin + "/api/auth/csrf").json().get("csrfToken")
    if not token:
        raise RuntimeError("Dayforce anonymous search CSRF token unavailable")
    out, seen = [], set()
    offset = 0
    for _ in range(40):
        payload = req("POST", f"{origin}/api/geo/{namespace}/jobposting/search", json={
            "clientNamespace": namespace, "jobBoardCode": board,
            "cultureCode": culture, "paginationStart": offset,
        }, headers={"X-CSRF-TOKEN": token, "Referer": src["URL"]}).json()
        if not isinstance(payload, dict) or not isinstance(payload.get("jobPostings"), list):
            raise RuntimeError("Dayforce returned an unexpected search inventory")
        rows = payload["jobPostings"]
        if not rows:
            if offset < int(payload.get("maxCount") or 0):
                raise RuntimeError("Dayforce search ended before its reported total")
            return out
        page_ids = {str(row.get("jobPostingId")) for row in rows if isinstance(row, dict)}
        if page_ids.issubset(seen):
            raise RuntimeError("Dayforce search repeated a page")
        for row in rows:
            if not isinstance(row, dict) or row.get("clientNamespace", "").lower() != namespace.lower():
                continue
            identifier = str(row.get("jobPostingId") or "")
            if not identifier.isdigit() or identifier in seen:
                continue
            seen.add(identifier)
            title = clean(row.get("jobTitle"))
            desc = format_description(row.get("jobDescription"))
            posted = pdate(row.get("postingStartTimestampUTC"))
            role_type = jobtype(title, strip_html(desc))
            if not title or not posted or not job_is_fresh_date(posted, role_type, src["Company"]) or len(strip_html(desc)) < 200:
                continue
            expires = row.get("postingExpiryTimestampUTC")
            if expires and dtparser.parse(expires) <= datetime.now(ZoneInfo("UTC")):
                continue
            locations = [location for location in row.get("postingLocations") or []
                if location.get("isoCountryCode") in {"US", "CA"}]
            if not locations:
                continue
            location = next((item for item in locations if clean(item.get("cityName"))), locations[0])
            city = clean(location.get("cityName"))
            if not city and row.get("hasVirtualLocation") is True:
                city = "Remote"
            url = f"{origin}/{culture}/{namespace}/{board}/jobs/{identifier}"
            out.append(Job(
                identifier, title, src["Company"], desc, posted, role_type,
                "Internships" if role_type == "Internship"
                else category(title, desc, src.get("Industry", ""), src["Company"]),
                url, src["URL"], src["URL"], "",
                normalize_work_arrangement(desc, "Remote" if row.get("hasVirtualLocation") is True else ""),
                city, clean(location.get("stateCode")), location["isoCountryCode"],
            ))
        offset += len(rows)
        if offset >= int(payload.get("maxCount") or offset):
            print(f"Dayforce public {src['Company']}: enumerated={len(seen)} eligible={len(out)}")
            return out
    raise RuntimeError("Dayforce search exceeded bounded pagination")


def dayforce(src):
    """Dedicated Dayforce collector using its anonymous external JobFeeds API."""
    if urlparse(src["URL"]).netloc.lower() == "jobs.dayforcehcm.com":
        return dayforce_public_search(src)
    tenants, board = _dayforce_candidates(src["URL"])
    if not tenants:
        raise RuntimeError("Dayforce tenant not inferable")

    rows = []
    last_error = None
    used_tenant = ""

    # Official Dayforce external job-board feed. Try inferred tenant candidates
    # because legacy branded URLs can expose both a host tenant and site slug.
    for tenant in tenants:
        endpoint = f"https://www.dayforcehcm.com/api/{tenant}/V1/JobFeeds"
        param_sets = []
        if board:
            param_sets.append({
                "includeActivePostingOnly": "true",
                "internalJobBoardCode": board,
            })
        param_sets.append({"includeActivePostingOnly": "true"})

        for params in param_sets:
            try:
                r = req(
                    "GET",
                    endpoint,
                    params=params,
                    headers={"Accept": "application/json, application/xml, text/xml;q=0.9"},
                )
                candidate_rows = _dayforce_payload_rows(r)
                if candidate_rows:
                    rows = candidate_rows
                    used_tenant = tenant
                    break
            except Exception as e:
                last_error = e
                continue
        if rows:
            break

    # If the external feed is disabled for a customer, preserve the existing
    # structured HTML/JSON-LD fallback rather than aborting the source.
    if not rows:
        # Current jobs.dayforcehcm.com boards use a CSRF-protected search
        # application rather than the legacy anonymous JobFeeds endpoint.
        # Render the public board and capture only its own discovered jobs.
        if "jobs.dayforcehcm.com" in urlparse(src["URL"]).netloc.lower():
            modern = _dayforce_modern_rendered(src)
            if modern:
                return modern
        try:
            fallback = ats_html(src)
            if fallback:
                return fallback
        except Exception:
            pass
        if last_error:
            return []
        return []

    out = []
    seen = set()
    for item in rows:
        pd = pdate(_dayforce_get(item, "DatePosted", "PostedDate", "DateCreated", "LastUpdated"))
        if not pd or pd < CUTOFF:
            continue

        title = clean(str(_dayforce_get(item, "Title", "JobTitle")))
        if not title:
            continue

        desc_raw = str(_dayforce_get(item, "Description", "JobDescription", "PostingDescription"))
        desc = format_description(desc_raw)
        if len(desc) < 80:
            continue

        city = clean(str(_dayforce_get(item, "City")))
        state = clean(str(_dayforce_get(item, "State", "StateProvince")))
        country = clean(str(_dayforce_get(item, "Country")))
        postal = clean(str(_dayforce_get(item, "PostalCode", "ZipCode")))
        loc = ", ".join(x for x in [city, state] if x)
        if not loc:
            loc = clean(str(_dayforce_get(item, "Location", "LocationName")))

        details_url = clean(str(_dayforce_get(item, "JobDetailsUrl", "JobDetailUrl", "DisplayUrl")))
        apply_url = clean(str(_dayforce_get(item, "ApplyUrl", "ApplicationUrl")))

        # Never emit the localhost placeholder shown in Dayforce's sample data.
        url = details_url if details_url and "localhost" not in details_url.lower() else apply_url
        if not url:
            continue
        if url.startswith("/"):
            url = urljoin(src["URL"], url)

        jid = clean(str(_dayforce_get(
            item, "ReferenceNumber", "JobPostingId", "JobId", "RequisitionId", "ParentRequisitionCode"
        )))
        if not jid:
            m = re.search(r"(?i)(?:jobId=|/Posting/View/|/jobs?/)([A-Za-z0-9_-]+)", url)
            jid = m.group(1) if m else hashlib.sha1(url.encode()).hexdigest()[:16]

        ded_key = (jid, url)
        if ded_key in seen:
            continue
        seen.add(ded_key)

        jt = _dayforce_jobtype(title, item)
        country_out = country or infer_country(loc, src["Company"], desc)

        out.append(Job(
            jid,
            title,
            src["Company"],
            desc,
            pd,
            jt,
            category(title, desc, src["Industry"], src["Company"]),
            url,
            src["URL"],
            src["URL"],
            "",
            normalize_work_arrangement(desc, loc),
            city or loc,
            state,
            country_out,
        ))

    return out

def _jsonld_jobs(soup):
    """Return JobPosting JSON-LD objects found on a detail page."""
    found = []
    for tag in soup.find_all("script", attrs={"type": re.compile(r"ld\+json", re.I)}):
        raw = tag.string or tag.get_text() or ""
        if not raw.strip():
            continue
        try:
            data = json.loads(raw)
        except Exception:
            continue

        stack = data if isinstance(data, list) else [data]
        while stack:
            obj = stack.pop()
            if isinstance(obj, list):
                stack.extend(obj)
                continue
            if not isinstance(obj, dict):
                continue
            graph = obj.get("@graph")
            if isinstance(graph, list):
                stack.extend(graph)
            typ = obj.get("@type")
            types = typ if isinstance(typ, list) else [typ]
            if any(str(x).lower() == "jobposting" for x in types if x):
                found.append(obj)
    return found


def _location_from_jsonld(jp):
    locs = jp.get("jobLocation") or []
    if isinstance(locs, dict):
        locs = [locs]
    parts = []
    for loc in locs:
        if not isinstance(loc, dict):
            continue
        addr = loc.get("address") or {}
        if not isinstance(addr, dict):
            continue
        bits = [
            clean(addr.get("addressLocality")),
            clean(addr.get("addressRegion")),
            clean(addr.get("addressCountry")),
        ]
        val = ", ".join(x for x in bits if x)
        if val:
            parts.append(val)
    if parts:
        return " / ".join(dict.fromkeys(parts))

    applicant = jp.get("applicantLocationRequirements")
    if isinstance(applicant, dict):
        applicant = [applicant]
    if isinstance(applicant, list):
        vals = []
        for x in applicant:
            if isinstance(x, dict):
                vals.append(clean(x.get("name")))
        vals = [x for x in vals if x]
        if vals:
            return " / ".join(vals)
    return ""


def _employment_text(jp):
    et = jp.get("employmentType") or ""
    if isinstance(et, list):
        et = " ".join(str(x) for x in et)
    return clean(str(et))


def _job_from_detail(src, url, html_text):
    """Parse a detail page, preferring schema.org JobPosting."""
    soup = BeautifulSoup(html_text, "html.parser")
    json_jobs = _jsonld_jobs(soup)
    if not json_jobs and urlparse(url).hostname == "jobs.lionsgate.com":
        title_node = soup.select_one('[itemprop="title"]')
        date_node = soup.select_one('[itemprop="datePosted"]')
        description_node = soup.select_one('[itemprop="description"]')
        location_node = soup.select_one('[itemprop="jobLocation"]')
        if title_node and date_node and description_node and location_node:
            address = {
                node["itemprop"]: node.get("content") or node.get_text(" ", strip=True)
                for node in location_node.select("[itemprop^=address]")
            }
            if address.get("addressCountry") not in {"US", "CA"}:
                return None
            json_jobs = [{
                "title": title_node.get("content") or title_node.get_text(" ", strip=True),
                "datePosted": date_node.get("content") or date_node.get_text(" ", strip=True),
                "description": description_node.decode_contents(),
                "jobLocation": {"address": address},
            }]

    if json_jobs:
        jp = json_jobs[0]
        organization = jp.get("hiringOrganization") or {}
        if (
            (_is_disney_url(url) or clean(src.get("Company", "")).casefold() == "rtdna")
            and isinstance(organization, dict)
            and clean(organization.get("name"))
        ):
            src = {**src, "Company": clean(organization["name"])}
        title = clean(jp.get("title") or "")
        desc_html = jp.get("description") or ""
        desc = format_description(desc_html)
        pd = pdate(jp.get("datePosted"))
        valid_through = pdate(jp.get("validThrough"))
        loc = _location_from_jsonld(jp)
        canonical = clean(jp.get("url") or "")
        apply_url = canonical if canonical.startswith("http") else url
        ident = jp.get("identifier") or {}
        jid = ""
        if isinstance(ident, dict):
            jid = clean(str(ident.get("value") or ident.get("name") or ""))
        elif ident:
            jid = clean(str(ident))

        if not title:
            h1 = soup.find("h1")
            title = clean(h1.get_text(" ") if h1 else "")
        if not desc:
            main = soup.find("main") or soup.find("article") or soup
            desc = clean(main.get_text(" "))
        title = _clean_import_title(title, src["Company"], desc or str(soup))

        if pd and (pd >= CUTOFF or clean(src.get("Company", "")).casefold() in LIVE_JOB_BOARD_COMPANIES) and title and len(desc) >= 200:
            return Job(
                jid or hashlib.sha1(apply_url.encode()).hexdigest()[:16],
                title,
                src["Company"],
                desc,
                pd,
                jobtype(title, _employment_text(jp)),
                category(title, desc, src["Industry"], src["Company"]),
                apply_url,
                src["URL"],
                src["URL"],
                "",
                normalize_work_arrangement(desc, loc),
                loc,
                "",
                infer_country(loc, src["Company"], desc),
                valid_through,
            )

    # HTML fallback for ATS pages that do not expose JSON-LD.
    txt = clean(soup.get_text(" "))
    h1 = soup.find("h1")
    title = clean(h1.get_text(" ") if h1 else (soup.title.get_text(" ") if soup.title else ""))

    date_patterns = [
        r"(?:date posted|posted date|posted|posting date|published)\s*:?\s*"
        r"([A-Za-z]+\s+\d{1,2},\s+20\d{2}|\d{1,2}/\d{1,2}/20\d{2}|"
        r"\d{4}-\d{2}-\d{2}|\d+\s+days?\s+ago)",
    ]
    pd = None
    # TalentBrew/Disney detail pages store the canonical posting date in a
    # data attribute instead of visible text.
    for node in soup.select("[data-tm-job-date-posted]"):
        pd = pdate(node.get("data-tm-job-date-posted"))
        if pd:
            break
    if not pd:
        for pat in date_patterns:
            m = re.search(pat, txt, re.I)
            if m:
                pd = pdate(m.group(1))
                if pd:
                    break
    if not pd or (pd < CUTOFF and clean(src.get("Company", "")).casefold() not in LIVE_JOB_BOARD_COMPANIES):
        return None

    main = (
        soup.find("main")
        or soup.find("article")
        or soup.find(attrs={"class": re.compile(r"(job.?description|job.?detail|posting)", re.I)})
        or soup
    )
    desc = clean(main.get_text(" "))
    title = _clean_import_title(title, src["Company"], str(main))
    if not title or len(desc) < 200:
        return None

    return Job(
        hashlib.sha1(url.encode()).hexdigest()[:16],
        title,
        src["Company"],
        desc,
        pd,
        jobtype(title, txt),
        category(title, desc, src["Industry"], src["Company"]),
        url,
        src["URL"],
        src["URL"],
        "",
        normalize_work_arrangement(desc, txt),
        "",
        "",
        infer_country(txt, src["Company"], desc),
    )


ATS_JOB_HINTS = {
    "paylocity": [
        r"/recruiting/jobs/details/\d+", r"/Recruiting/Jobs/Details/\d+",
        r"/recruiting/jobs/\d+", r"jobId=\d+",
    ],
    "icims": [
        r"/jobs/\d+/", r"/jobs/\d+$", r"/jobs/\d+/.+?/job",
        r"jobid=\d+",
    ],
    "jazzhr": [
        r"/apply/[A-Za-z0-9_-]+/",
        r"/apply/[A-Za-z0-9_-]+$",
    ],
    "applytojob": [
        r"/apply/[A-Za-z0-9_-]+/",
        r"/apply/[A-Za-z0-9_-]+$",
    ],
    "dayforce": [
        r"/job/", r"/jobs/", r"/CandidatePortal/.+?/jobs/",
        r"/candidateportal/.+?/job/", r"jobPostingId=",
    ],
    "ukg": [
        r"/JobBoard/.+?/OpportunityDetail\?opportunityId=",
        r"/JobBoard/.+?/JobDetail/", r"opportunityId=[0-9a-f-]+",
        r"/job/",
    ],
    "ultipro": [
        r"/JobBoard/.+?/OpportunityDetail\?opportunityId=",
        r"/JobBoard/.+?/JobDetail/",
        r"/job/",
    ],
    "adp": [
        r"/cx/job-details", r"/job-details", r"/cx/job-detail",
        r"reqId=[A-Za-z0-9_-]+", r"requisitionId=[A-Za-z0-9_-]+",
        r"[?&]r=\d+",
    ],
    "oracle": [
        r"/job/", r"/jobs/", r"/requisitions/",
        r"/sites/.+?/job/", r"/sites/.+?/requisitions/",
        r"requisitionId=",
    ],
    "taleo": [
        r"jobdetail",
        r"job=",
        r"/job/",
    ],
    "breezy": [
        r"/p/[A-Za-z0-9_-]+/",
        r"/p/[A-Za-z0-9_-]+$",
    ],
    "paycom": [
        r"/jobs/\d+",
        r"jobid=\d+",
        r"job=\d+",
    ],
    "rippling": [
        r"/jobs/",
        r"/job/",
    ],
    "jobscore": [
        r"/jobs/",
        r"/job/",
    ],
    "paycor": [
        r"career/JobIntroduction\.action",
        r"jobId=",
        r"/job/",
    ],
    "isolved": [
        r"/jobs/\d+",
        r"/job/",
    ],
    "workable": [r"/j/[A-Za-z0-9]+/?$"],
    "jobvite": [r"/job/[A-Za-z0-9_-]+/?$", r"/jobs/\d+/?$"],
    "betterteam": [
        # Betterteam tenant boards use root-level slugs for individual jobs,
        # e.g. /bilingual-sales-consultant-26, not /job/... paths.
        r"/jobs/",
        r"/job/",
        r"betterteam\.com/[A-Za-z0-9][A-Za-z0-9_-]+/?(?:[?#].*)?$",
    ],
}


def _ats_family(src):
    a = clean(src.get("ATS", "")).lower()
    u = clean(src.get("URL", "")).lower()
    joined = a + " " + u
    if "paylocity" in joined:
        return "paylocity"
    if "icims" in joined:
        return "icims"
    if "applytojob" in joined or "jazzhr" in joined:
        return "jazzhr"
    if "dayforce" in joined:
        return "dayforce"
    if "ultipro" in joined or "ukg" in joined:
        return "ukg"
    if "adp" in joined:
        return "adp"
    if "oracle" in joined:
        return "oracle"
    if "taleo" in joined:
        return "taleo"
    if "breezy" in joined:
        return "breezy"
    if "paycom" in joined:
        return "paycom"
    if "rippling" in joined:
        return "rippling"
    if "jobscore" in joined:
        return "jobscore"
    if "paycor" in joined:
        return "paycor"
    if "isolved" in joined:
        return "isolved"
    if "betterteam" in joined:
        return "betterteam"
    if "workable" in joined:
        return "workable"
    if "jobvite" in joined:
        return "jobvite"
    return ""


KNOWN_ATS_HOST_TOKENS = (
    "adp.com", "paylocity.com", "dayforcehcm.com", "dayforce.com",
    "icims.com", "ultipro.com", "ukg.com", "oraclecloud.com",
    "taleo.net", "breezy.hr", "applytojob.com", "jazz.co",
    "paycomonline.net", "rippling-ats.com", "jobscore.com",
    "recruitingbypaycor.com", "isolvedhire.com", "betterteam.com",
    "myworkdayjobs.com", "greenhouse.io", "jobvite.com",
)


def _known_ats_url(url):
    host = (urlparse(url).netloc or "").lower()
    return any(tok in host for tok in KNOWN_ATS_HOST_TOKENS)


def _candidate_urls_from_text(base, raw, patterns):
    """Extract absolute and escaped/relative ATS job URLs embedded in scripts."""
    found = set()
    text = html.unescape(raw or "").replace("\\/", "/")

    # Absolute URLs, including JSON-escaped strings after slash normalization.
    for m in re.finditer(r'https?://[^"\'<>\s]+', text):
        u = m.group(0).rstrip("\\,;)")
        if any(re.search(p, u, re.I) for p in patterns):
            found.add(u)

    # Relative URLs are common in React/Angular state blobs.
    for m in re.finditer(r'(?P<q>["\'])(?P<u>/[^"\']{4,500})(?P=q)', text):
        rel = m.group("u")
        u = urljoin(base, rel)
        if any(re.search(p, u, re.I) for p in patterns):
            found.add(u)

    return found


def _listing_next_links(page, soup):
    out = set()
    for a in soup.find_all("a", href=True):
        h = urljoin(page, a["href"])
        label = clean(a.get_text(" ")).lower()
        low = h.lower()
        if (
            re.search(r"\b(next|more jobs|load more|older)\b", label)
            or re.search(r"[?&](page|p|start|startrow|offset|from)=\d+", low)
            or re.search(r"/page/\d+", low)
        ):
            out.add(h)
    return out



def _icims_date_from_html(soup, raw):
    """Find an explicit iCIMS posting date without guessing from requisition ID."""
    # Structured/meta attributes used by different iCIMS career-center themes.
    attrs_to_check = (
        ("meta", {"itemprop": re.compile(r"datePosted", re.I)}, "content"),
        ("meta", {"property": re.compile(r"datePosted|published_time", re.I)}, "content"),
        ("meta", {"name": re.compile(r"datePosted|date_posted|posted", re.I)}, "content"),
        ("time", {"datetime": True}, "datetime"),
    )
    for tag, attrs, attr in attrs_to_check:
        for node in soup.find_all(tag, attrs=attrs):
            val = clean(node.get(attr) or node.get_text(" "))
            d = pdate(val)
            if d:
                return d

    # Hydrated application state / inline scripts can expose the date even when
    # the visible iCIMS template does not print it.
    normalized = html.unescape(raw or "").replace("\\/", "/")
    patterns = [
        r'["\'](?:datePosted|date_posted|postedDate|postingDate|createdDate)["\']\s*:\s*["\']([^"\']+)["\']',
        r'(?:Date Posted|Posted Date|Posting Date)\s*</?[^>]*>?\s*:?\s*'
        r'([A-Za-z]+\s+\d{1,2},\s+20\d{2}|\d{1,2}/\d{1,2}/20\d{2}|\d{4}-\d{2}-\d{2})',
    ]
    for pat in patterns:
        for m in re.finditer(pat, normalized, re.I):
            d = pdate(m.group(1))
            if d:
                return d
    return None


def _icims_detail(src, url, raw):
    """Parse an iCIMS detail page, requiring an explicit qualifying post date."""
    # First use the shared schema.org parser. Many iCIMS tenants expose
    # JobPosting JSON-LD even when the date is not visible in page text.
    j = _job_from_detail(src, url, raw)
    if j:
        return j

    soup = BeautifulSoup(raw, "html.parser")
    pd = _icims_date_from_html(soup, raw)
    if not pd or pd < CUTOFF:
        return None

    h1 = soup.find("h1")
    title = clean(h1.get_text(" ") if h1 else "")
    if not title:
        title_node = soup.find(attrs={"class": re.compile(r"(iCIMS_Header|job.?title|title)", re.I)})
        title = clean(title_node.get_text(" ") if title_node else "")
    if not title:
        return None

    # iCIMS commonly labels location/type/ID in the header/profile fields.
    txt = clean(soup.get_text(" "))
    loc = ""
    loc_node = soup.find(string=re.compile(r"Job Locations?", re.I))
    if loc_node:
        parent = loc_node.parent
        if parent:
            block = clean(parent.parent.get_text(" ") if parent.parent else parent.get_text(" "))
            m = re.search(r"Job Locations?\s+(.+?)(?:\s+ID\b|\s+Category\b|\s+Type\b|$)", block, re.I)
            if m:
                loc = clean(m.group(1))

    jid = ""
    m = re.search(r"\bID\s+((?:20\d{2}-)?\d{3,})\b", txt, re.I)
    if m:
        jid = clean(m.group(1))
    if not jid:
        m = re.search(r"/jobs/(\d+)", url, re.I)
        if m:
            jid = m.group(1)

    main = (
        soup.find(id=re.compile(r"(iCIMS_JobContent|job.?content|job.?description)", re.I))
        or soup.find(attrs={"class": re.compile(r"(iCIMS_JobContent|job.?description|job.?detail)", re.I)})
        or soup.find("main")
        or soup
    )
    desc = clean(main.get_text(" "))
    if len(desc) < 200:
        return None

    canonical = url.split("#", 1)[0]
    return Job(
        jid or hashlib.sha1(canonical.encode()).hexdigest()[:16],
        title,
        src["Company"],
        desc,
        pd,
        jobtype(title, txt),
        category(title, desc, src["Industry"], src["Company"]),
        canonical,
        src["URL"],
        src["URL"],
        "",
        normalize_work_arrangement(desc, loc or txt),
        loc,
        "",
        infer_country(loc or txt, src["Company"], desc),
    )


def icims(src):
    """Dedicated public iCIMS Career Center collector.

    iCIMS search pages are server-rendered and paginated with `pr=`. We
    enumerate those pages directly, then parse each real /jobs/<id>/.../job
    detail page. We never infer a posting date from the requisition number.
    """
    start = src["URL"]
    parsed = urlparse(start)
    base = f"{parsed.scheme}://{parsed.netloc}"
    # Force the public search view while preserving tenant-specific query args.
    if "/jobs/search" not in parsed.path.lower():
        start = base + "/jobs/search?ss=1"

    queue = [start]
    seen_pages = set()
    links = set()

    while queue and len(seen_pages) < 60 and len(links) < 2500:
        page = queue.pop(0)
        if page in seen_pages:
            continue
        seen_pages.add(page)

        try:
            r = req("GET", page)
        except Exception:
            # A broken iSolved board must not create a crawler-wide error.
            continue

        final_url = str(getattr(r, "url", "") or page)
        final_host = urlparse(final_url).netloc.lower()
        final_path = urlparse(final_url).path.lower()

        # Some retired/public iSolved boards redirect crawlers to the admin
        # portal or /Help. Those destinations are not job boards and should be
        # treated as non-enumerable rather than followed or surfaced as errors.
        if (
            "admin.isolvedhire.com" in final_host
            or final_path.startswith("/help")
            or "/help/" in final_path
        ):
            continue

        soup = BeautifulSoup(r.text, "html.parser")

        for a in soup.find_all("a", href=True):
            h = urljoin(page, a["href"])
            hp = urlparse(h)
            if hp.netloc.lower() != parsed.netloc.lower():
                continue
            if re.search(r"/jobs/\d+/.+?/job(?:[/?#]|$)", h, re.I):
                links.add(h.split("#", 1)[0])
                continue
            # iCIMS pagination uses pr=0, pr=1, ... rather than page=.
            if "/jobs/search" in hp.path.lower() and re.search(r"[?&]pr=\d+", h, re.I):
                if h not in seen_pages:
                    queue.append(h)

        # Some tenants hydrate links into scripts.
        links.update(
            u for u in _candidate_urls_from_text(
                page, r.text, [r"/jobs/\d+/.+?/job(?:[/?#]|$)"]
            )
            if urlparse(u).netloc.lower() == parsed.netloc.lower()
        )

    out = []
    for url in sorted(links):
        try:
            rr = req("GET", url)
            j = _icims_detail(src, url, rr.text)
            if j:
                out.append(j)
        except Exception:
            # One closed iCIMS requisition must not abort the employer.
            continue
    return out


def _ukg_parts(url):
    """Return (base, tenant, board) for a public UKG/UltiPro Recruiting board."""
    p = urlparse(url)
    m = re.search(
        r"^/([^/]+)/JobBoard/([0-9a-f-]{36})(?:/|$)",
        p.path,
        re.I,
    )
    if not m:
        return None
    base = f"{p.scheme or 'https'}://{p.netloc}"
    return base, m.group(1), m.group(2)


def _ukg_posted_date(raw, soup=None):
    """Extract UKG's explicit Posted date; never substitute Updated."""
    s = html.unescape(raw or "").replace("\\/", "/")
    patterns = [
        r"Opportunity\.OpportunityDetail\.PostedLabel\s*:?\s*"
        r"(?:</?[^>]+>\s*)*"
        r"([A-Za-z]+\s+\d{1,2},\s+20\d{2})",
        r"(?:Posted|Date Posted|Posted Date)\s*:?\s*"
        r"(?:</?[^>]+>\s*)*"
        r"([A-Za-z]+\s+\d{1,2},\s+20\d{2}|\d{1,2}/\d{1,2}/20\d{2}|\d{4}-\d{2}-\d{2})",
        r'["\'](?:postedDate|datePosted|postingDate)["\']\s*:\s*["\']([^"\']+)["\']',
    ]
    for pat in patterns:
        m = re.search(pat, s, re.I)
        if m:
            d = pdate(strip_html(m.group(1)))
            if d:
                return d

    if soup:
        # Some tenants render the resource key as a label followed by a sibling.
        for node in soup.find_all(string=re.compile(r"PostedLabel|Date Posted|Posted Date", re.I)):
            parent = node.parent
            if not parent:
                continue
            candidates = []
            if parent.next_sibling:
                candidates.append(str(parent.next_sibling))
            if parent.parent:
                candidates.append(parent.parent.get_text(" "))
            for val in candidates:
                m = re.search(
                    r"([A-Za-z]+\s+\d{1,2},\s+20\d{2}|\d{1,2}/\d{1,2}/20\d{2}|\d{4}-\d{2}-\d{2})",
                    clean(val),
                    re.I,
                )
                if m:
                    d = pdate(m.group(1))
                    if d:
                        return d
    return None


def _ukg_location(text):
    """Best-effort location from UKG's Locations block."""
    t = clean(text)
    # Prefer a conventional city/state pair from the location block.
    m = re.search(r"\b([A-Za-z .'\-]+),\s*([A-Z]{2})\s+\d{5}(?:-\d{4})?\b", t)
    if m:
        return clean(f"{m.group(1)}, {m.group(2)}")
    m = re.search(r"\b([A-Za-z .'\-]+),\s*([A-Z]{2})\b", t)
    if m:
        return clean(f"{m.group(1)}, {m.group(2)}")
    if re.search(r"\bRemote\b", t, re.I):
        return "Remote"
    if re.search(r"\bNationwide\b", t, re.I):
        return "Nationwide"
    return ""


def _ukg_detail(src, url, raw):
    """Parse one public UKG Pro Recruiting OpportunityDetail page."""
    # UKG embeds the complete public job as JSON in its Knockout constructor.
    # Its HTML headings/description are placeholders until JavaScript runs.
    embedded = re.search(
        r"new\s+US\.Opportunity\.CandidateOpportunityDetail\s*\(\s*", raw
    )
    if embedded:
        try:
            payload, _ = json.JSONDecoder().raw_decode(raw[embedded.end():])
        except (ValueError, TypeError):
            return None
        return _ukg_embedded_job(src, url, payload)

    soup = BeautifulSoup(raw, "html.parser")
    pd = _ukg_posted_date(raw, soup)
    if not pd or (pd < CUTOFF and clean(src.get("Company", "")).casefold() not in LIVE_JOB_BOARD_COMPANIES):
        return None

    # UKG detail pages put the actual title in H1.
    h1 = soup.find("h1")
    title = clean(h1.get_text(" ") if h1 else "")
    if not title:
        title_node = soup.find(attrs={"class": re.compile(r"(job.?title|opportunity.?title|title)", re.I)})
        title = clean(title_node.get_text(" ") if title_node else "")
    if not title or "pagetitle" in title.lower():
        # Resource-key templates sometimes leave the H1 untranslated in raw HTML.
        m = re.search(r'<h1[^>]*>\s*([^<]{3,200})\s*</h1>', raw, re.I | re.S)
        title = clean(strip_html(m.group(1))) if m else title
    if not title or "pagetitle" in title.lower():
        return None

    full_text = clean(soup.get_text(" "))

    # Requisition number is stable and preferable to the opportunity GUID.
    jid = ""
    m = re.search(
        r"Opportunity\.Opportunities\.RequisitionNumber\s*:?\s*"
        r"([A-Z0-9_-]{4,})",
        full_text,
        re.I,
    )
    if m:
        jid = clean(m.group(1))
    if not jid:
        q = parse_qs(urlparse(url).query)
        jid = clean((q.get("opportunityId") or [""])[0])
    if not jid:
        jid = hashlib.sha1(url.encode()).hexdigest()[:16]

    # Description is usually under JobDetails/Description; use the relevant
    # content container when identifiable and otherwise the main page.
    main = (
        soup.find(attrs={"class": re.compile(r"(opportunity.?detail|job.?details|job.?description)", re.I)})
        or soup.find(id=re.compile(r"(opportunity.?detail|job.?details|job.?description)", re.I))
        or soup.find("main")
        or soup
    )
    desc = clean(main.get_text(" "))
    if len(desc) < 200:
        return None

    # Pull location from the Locations block when possible, then fall back.
    loc_text = ""
    loc_key = soup.find(string=re.compile(r"CompanyInformation\.Locations|Job Locations?", re.I))
    if loc_key and loc_key.parent and loc_key.parent.parent:
        loc_text = clean(loc_key.parent.parent.get_text(" "))
    loc = _ukg_location(loc_text or full_text)

    jt_context = full_text
    canonical = url.split("#", 1)[0]
    return Job(
        jid,
        title,
        src["Company"],
        desc,
        pd,
        jobtype(title, jt_context),
        category(title, desc, src["Industry"], src["Company"]),
        canonical,
        src["URL"],
        src["URL"],
        "",
        normalize_work_arrangement(desc, loc or jt_context),
        loc,
        "",
        infer_country(loc or jt_context, src["Company"], desc),
    )


def ukg(src):
    """Dedicated UKG Pro Recruiting / UltiPro public-board collector.

    UKG boards enumerate opportunities through the public POST endpoint:
      /JobBoardView/LoadSearchResults
    using opportunitySearch Top/Skip pagination. Detail pages remain canonical
    public OpportunityDetail URLs and are parsed by the existing strict parser.
    """
    parts = _ukg_parts(src["URL"])
    if not parts:
        return ats_html(src)

    base, tenant, board = parts
    board_root = f"{base}/{tenant}/JobBoard/{board}"
    list_url = board_root + "/JobBoardView/LoadSearchResults"
    detail_urls = set()

    # Current UKG Pro public board contract. Keep the body deliberately minimal;
    # filters/search are empty because MJR wants every public opportunity.
    skip = 0
    page_size = 50
    prior_ids = set()

    while skip < 5000:
        body = {
            "opportunitySearch": {
                "Top": page_size,
                "Skip": skip,
                "QueryString": "",
                "OrderBy": [
                    {
                        "Value": "postedDateDesc",
                        "PropertyName": "PostedDate",
                        "Ascending": False,
                    }
                ],
                "Filters": [
                    {
                        "t": "TermsSearchFilterDto",
                        "fieldName": 4,
                        "extra": None,
                        "values": [],
                    },
                    {
                        "t": "TermsSearchFilterDto",
                        "fieldName": 5,
                        "extra": None,
                        "values": [],
                    },
                    {
                        "t": "TermsSearchFilterDto",
                        "fieldName": 6,
                        "extra": None,
                        "values": [],
                    },
                ],
            },
            "matchCriteria": {
                "PreferredJobs": [],
                "Educations": [],
                "LicenseAndCertifications": [],
                "Skills": [],
                "hasNoLicenses": False,
                "SkippedSkills": [],
            },
        }

        try:
            r = req(
                "POST",
                list_url,
                json=body,
                headers={
                    "Accept": "application/json, text/plain, */*",
                    "Content-Type": "application/json;charset=UTF-8",
                    "Referer": board_root + "/",
                    "X-Requested-With": "XMLHttpRequest",
                },
            )
            payload = r.json()
        except Exception as e:
            print(
                f"UKG list API failed {src.get('Company','')}: "
                f"{type(e).__name__}: {clean(str(e))[:160]}"
            )
            break

        # UKG deployments have used several wrappers. Recursively collect only
        # dictionaries that contain a real opportunity GUID.
        rows = []

        # The canonical UKG response contains an "opportunities" array. Feed
        # those rows directly to the generic recursive walker below while still
        # tolerating alternate wrappers used by older tenants.
        canonical = payload.get("opportunities") if isinstance(payload, dict) else None
        if isinstance(canonical, list):
            for item in canonical:
                if not isinstance(item, dict):
                    continue
                oid = clean(str(
                    item.get("Id")
                    or item.get("id")
                    or item.get("OpportunityId")
                    or item.get("opportunityId")
                    or ""
                ))
                if re.fullmatch(r"[0-9a-f-]{36}", oid, re.I):
                    rows.append((oid, item))

        def walk(obj):
            if isinstance(obj, dict):
                oid = clean(str(
                    obj.get("OpportunityId")
                    or obj.get("opportunityId")
                    or obj.get("Id")
                    or obj.get("id")
                    or ""
                ))
                if re.fullmatch(r"[0-9a-f-]{36}", oid, re.I):
                    rows.append((oid, obj))
                for v in obj.values():
                    if isinstance(v, (dict, list)):
                        walk(v)
            elif isinstance(obj, list):
                for v in obj:
                    walk(v)
        walk(payload)

        page_ids = set()
        for oid, row in rows:
            if oid in page_ids:
                continue
            page_ids.add(oid)
            detail_urls.add(
                f"{board_root}/OpportunityDetail?opportunityId={oid}"
            )

        print(
            f"UKG list {src.get('Company','')}: skip={skip} "
            f"rows={len(page_ids)}"
        )

        if not page_ids or page_ids.issubset(prior_ids):
            break
        prior_ids |= page_ids

        # Respect common total-count fields when exposed.
        total = None
        if isinstance(payload, dict):
            for k in (
                "Total", "total", "TotalCount", "totalCount",
                "OpportunityCount", "opportunityCount",
            ):
                try:
                    if payload.get(k) is not None:
                        total = int(payload.get(k))
                        break
                except Exception:
                    pass
        if total is not None and len(prior_ids) >= total:
            break
        if len(page_ids) < page_size:
            break
        skip += page_size

    # Compatibility fallback: older tenants may still expose opportunity links
    # in board HTML/application state. Keep this bounded so a broken board never
    # slows the full crawl materially.
    if not detail_urls:
        start_url = board_root + "/?q=&o=postedDateDesc&w=&wc=&we=&wpst="
        try:
            r = req("GET", start_url)
            raw = html.unescape(r.text or "").replace("\\/", "/")
            soup = BeautifulSoup(r.text, "html.parser")

            for a in soup.find_all("a", href=True):
                h = urljoin(start_url, a["href"])
                hp = urlparse(h)
                if hp.netloc.lower() != urlparse(base).netloc.lower():
                    continue
                if "opportunitydetail" not in hp.path.lower():
                    continue
                oid = clean((parse_qs(hp.query).get("opportunityId") or [""])[0])
                if re.fullmatch(r"[0-9a-f-]{36}", oid, re.I):
                    detail_urls.add(
                        f"{board_root}/OpportunityDetail?opportunityId={oid}"
                    )

            for m in re.finditer(
                r"[\"'](?:opportunityId|OpportunityId)[\"']\s*:\s*[\"']([0-9a-f-]{36})[\"']",
                raw,
                re.I,
            ):
                detail_urls.add(
                    f"{board_root}/OpportunityDetail?opportunityId={m.group(1)}"
                )
        except Exception as exc:
            print(f"Paycom rendered fallback error: {type(exc).__name__}: {exc}")

    out = []
    seen_ids = set()
    for url in sorted(detail_urls):
        try:
            rr = req("GET", url)
            j = _ukg_detail(src, url, rr.text)
            if j and j.id not in seen_ids:
                seen_ids.add(j.id)
                out.append(j)
        except Exception:
            # Closed/stale opportunities must not abort the employer.
            continue

    print(
        f"UKG direct {src.get('Company','')}: "
        f"details={len(detail_urls)} parsed={len(out)}"
    )
    return out


def _oracle_parts(url):
    """Return (origin, siteNumber) for an Oracle Fusion Candidate Experience URL."""
    p = urlparse(url)
    m = re.search(
        r"/hcmUI/CandidateExperience/(?:[a-z]{2}(?:-[A-Z]{2})?/)?sites/([^/]+)/",
        p.path,
        re.I,
    )
    if not m:
        m = re.search(
            r"/hcmUI/CandidateExperience/(?:[a-z]{2}(?:-[A-Z]{2})?/)?sites/([^/?#]+)",
            p.path,
            re.I,
        )
    if not m:
        return None
    origin = f"{p.scheme or 'https'}://{p.netloc}"
    return origin, m.group(1)


def _oracle_items(payload):
    """Yield requisition rows across the common Oracle CE response shapes."""
    if not isinstance(payload, dict):
        return []

    rows = []

    # Common response: items[0].requisitionList[]
    for top in payload.get("items") or []:
        if not isinstance(top, dict):
            continue
        rl = top.get("requisitionList")
        if isinstance(rl, list):
            rows.extend(x for x in rl if isinstance(x, dict))
        elif isinstance(rl, dict):
            rows.extend(x for x in (rl.get("items") or []) if isinstance(x, dict))

        # Some releases expose the requisition object itself as an item.
        if any(
            k in top
            for k in (
                "Id",
                "RequisitionId",
                "RequisitionNumber",
                "Title",
                "ExternalTitle",
                "PostedDate",
                "PostedDateTime",
            )
        ):
            rows.append(top)

    # Defensive fallback for alternate wrappers.
    for key in ("requisitionList", "RequisitionList", "results", "jobs"):
        val = payload.get(key)
        if isinstance(val, list):
            rows.extend(x for x in val if isinstance(x, dict))
        elif isinstance(val, dict):
            rows.extend(x for x in (val.get("items") or []) if isinstance(x, dict))

    # De-dupe by likely Oracle job ID while preserving first occurrence.
    out = []
    seen = set()
    for row in rows:
        rid = clean(
            str(
                row.get("Id")
                or row.get("id")
                or row.get("SearchId")
                or row.get("RequisitionId")
                or row.get("requisitionId")
                or row.get("RequisitionNumber")
                or row.get("requisitionNumber")
                or ""
            )
        )
        key = rid or hashlib.sha1(
            json.dumps(row, sort_keys=True, default=str).encode()
        ).hexdigest()
        if key in seen:
            continue
        seen.add(key)
        out.append(row)
    return out


def _oracle_value(row, *names):
    """First non-empty Oracle field, case-insensitive."""
    if not isinstance(row, dict):
        return ""
    lower = {str(k).lower(): v for k, v in row.items()}
    for name in names:
        v = row.get(name)
        if v not in (None, "", [], {}):
            return v
        v = lower.get(name.lower())
        if v not in (None, "", [], {}):
            return v
    return ""


def _oracle_date(row):
    """Oracle public CE posting date. Do not substitute unrelated update dates."""
    for name in (
        "PostedDate",
        "postedDate",
        "PostedDateTime",
        "postedDateTime",
        "PostingStartDate",
        "postingStartDate",
        "ExternalPostedStartDate",
        "externalPostedStartDate",
    ):
        d = pdate(str(_oracle_value(row, name) or ""))
        if d:
            return d
    return None


def _oracle_location(row):
    for name in (
        "PrimaryLocation",
        "primaryLocation",
        "PrimaryLocationName",
        "primaryLocationName",
        "Location",
        "location",
        "LocationName",
        "locationName",
    ):
        val = _oracle_value(row, name)
        if isinstance(val, dict):
            for k in ("Name", "name", "DisplayName", "displayName"):
                if val.get(k):
                    return clean(str(val[k]))
        if val:
            return clean(str(val))

    # Some Oracle responses expose city/state/country as independent fields.
    city = clean(str(_oracle_value(row, "City", "city") or ""))
    state = clean(str(_oracle_value(row, "State", "state", "Region", "region") or ""))
    country = clean(str(_oracle_value(row, "Country", "country", "CountryName", "countryName") or ""))
    return clean(", ".join(x for x in (city, state, country) if x))


def _oracle_description(row):
    """Return Oracle description HTML without flattening source structure."""
    parts = []
    seen_text = set()
    for name in (
        "ExternalDescriptionStr",
        "externalDescriptionStr",
        "ExternalDescription",
        "externalDescription",
        "Description",
        "description",
        "ShortDescription",
        "shortDescription",
        "Responsibilities",
        "responsibilities",
        "Qualifications",
        "qualifications",
    ):
        val = _oracle_value(row, name)
        if not val:
            continue
        if isinstance(val, (dict, list)):
            val = json.dumps(val, ensure_ascii=False)
        formatted = format_description(str(val))
        text_key = strip_html(formatted)
        if text_key and text_key not in seen_text:
            seen_text.add(text_key)
            parts.append(formatted)
    return "\n".join(parts).strip()


def _oracle_detail_api(origin, site, rid):
    """Fetch a public Oracle CE detail object when available."""
    rid = clean(str(rid))
    if not rid:
        return {}

    endpoints = [
        (
            f"{origin}/hcmRestApi/resources/latest/recruitingCEJobRequisitionDetails",
            {
                "expand": "all",
                "onlyData": "true",
                "finder": f'ById;Id="{rid}",siteNumber={site}',
            },
        ),
        (
            f"{origin}/hcmRestApi/resources/latest/recruitingCEJobRequisitions/{rid}",
            {"onlyData": "true"},
        ),
    ]

    for url, params in endpoints:
        try:
            r = req(
                "GET",
                url,
                params=params,
                headers={
                    "Accept": "application/json, application/vnd.oracle.adf.resourcecollection+json",
                    "Ora-Irc-Language": "en",
                },
            )
            data = r.json()
            if isinstance(data, dict):
                items = data.get("items")
                if isinstance(items, list) and items and isinstance(items[0], dict):
                    return items[0]
                return data
        except Exception:
            continue
    return {}


def _oracle_job(src, origin, site, row):
    rid = clean(
        str(
            _oracle_value(
                row,
                "Id",
                "id",
                "SearchId",
                "searchId",
                "RequisitionId",
                "requisitionId",
                "RequisitionNumber",
                "requisitionNumber",
            )
            or ""
        )
    )
    if not rid:
        return None

    pd = _oracle_date(row)
    detail = {}

    # Listing rows may be intentionally compact. Fetch detail only when needed.
    title = clean(
        str(
            _oracle_value(
                row,
                "Title",
                "title",
                "ExternalTitle",
                "externalTitle",
                "RequisitionTitle",
                "requisitionTitle",
            )
            or ""
        )
    )
    desc = _oracle_description(row)
    loc = _oracle_location(row)

    if not pd or not title or len(desc) < 200:
        detail = _oracle_detail_api(origin, site, rid)
        if detail:
            if not pd:
                pd = _oracle_date(detail)
            if not title:
                title = clean(
                    str(
                        _oracle_value(
                            detail,
                            "Title",
                            "title",
                            "ExternalTitle",
                            "externalTitle",
                            "RequisitionTitle",
                            "requisitionTitle",
                        )
                        or ""
                    )
                )
            if len(desc) < 200:
                desc = _oracle_description(detail)
            if not loc:
                loc = _oracle_location(detail)

    if not pd or pd < CUTOFF or not title:
        return None

    combined = dict(row)
    if isinstance(detail, dict):
        combined.update({k: v for k, v in detail.items() if v not in (None, "", [], {})})

    # If API detail still lacks prose, use the real public job page as a final
    # structured fallback. This remains the canonical apply/detail URL.
    job_url = f"{origin}/hcmUI/CandidateExperience/en/sites/{site}/job/{rid}"
    if len(desc) < 200:
        try:
            rr = req("GET", job_url)
            soup = BeautifulSoup(rr.text, "html.parser")
            jld = _job_from_detail(src, job_url, rr.text)
            if jld:
                # Preserve Oracle's explicit listing/API posting date when present.
                jld.date = pd
                return jld
            main = soup.find("main") or soup
            page_desc = clean(main.get_text(" "))
            if len(page_desc) >= 200:
                desc = page_desc
        except Exception:
            pass

    if len(desc) < 200:
        return None

    reqnum = clean(
        str(
            _oracle_value(
                combined,
                "RequisitionNumber",
                "requisitionNumber",
                "JobNumber",
                "jobNumber",
            )
            or ""
        )
    )
    jid = reqnum or rid

    jt_text = " ".join(
        clean(str(_oracle_value(combined, x) or ""))
        for x in (
            "JobType",
            "jobType",
            "WorkerType",
            "workerType",
            "RegularOrTemporary",
            "regularOrTemporary",
            "FullPartTime",
            "fullPartTime",
            "WorkplaceType",
            "workplaceType",
        )
    )

    workplace = clean(
        str(_oracle_value(combined, "WorkplaceType", "workplaceType") or "")
    )
    arrangement_context = clean(f"{workplace} {loc} {desc}")

    country_hint = clean(
        str(
            _oracle_value(
                combined,
                "Country",
                "country",
                "CountryName",
                "countryName",
                "CountryCode",
                "countryCode",
            )
            or ""
        )
    )

    return Job(
        jid,
        title,
        src["Company"],
        desc,
        pd,
        jobtype(title, jt_text),
        category(title, desc, src["Industry"], src["Company"]),
        job_url,
        src["URL"],
        src["URL"],
        "",
        normalize_work_arrangement(desc, arrangement_context),
        loc,
        "",
        infer_country(country_hint or loc, src["Company"], desc),
    )


def oracle_recruiting(src):
    """Dedicated Oracle Fusion Recruiting Candidate Experience collector.

    Oracle's public CE job site calls recruitingCEJobRequisitions with the
    findReqs finder. `expand=requisitionList` is required to receive the actual
    posting rows. We page by limit/offset and construct the real Candidate
    Experience job URL from the returned requisition ID.
    """
    parts = _oracle_parts(src["URL"])
    if not parts:
        return ats_html(src)

    origin, site = parts
    endpoint = f"{origin}/hcmRestApi/resources/latest/recruitingCEJobRequisitions"

    limit = 200
    offset = 0
    max_pages = 25
    rows = []

    headers = {
        "Accept": "application/json, application/vnd.oracle.adf.resourcecollection+json",
        "Ora-Irc-Language": "en",
    }

    for _ in range(max_pages):
        params = {
            "onlyData": "true",
            "expand": "requisitionList",
            "finder": f"findReqs;siteNumber={site},limit={limit},offset={offset}",
        }

        try:
            r = req("GET", endpoint, params=params, headers=headers)
            payload = r.json()
        except Exception:
            # Some Oracle releases accept limit/offset only as regular query args.
            params = {
                "onlyData": "true",
                "expand": "requisitionList",
                "finder": f"findReqs;siteNumber={site}",
                "limit": limit,
                "offset": offset,
            }
            r = req("GET", endpoint, params=params, headers=headers)
            payload = r.json()

        page_rows = _oracle_items(payload)
        if not page_rows:
            break

        rows.extend(page_rows)

        # Oracle can return total count in several locations.
        total = None
        candidates = [payload]
        if isinstance(payload, dict):
            candidates += [
                x for x in (payload.get("items") or []) if isinstance(x, dict)
            ]
        for obj in candidates:
            for key in (
                "TotalJobsCount",
                "totalJobsCount",
                "TotalResults",
                "totalResults",
                "count",
            ):
                try:
                    val = int(obj.get(key))
                    if val >= 0:
                        total = val
                        break
                except Exception:
                    pass
            if total is not None:
                break

        offset += limit
        if total is not None and offset >= total:
            break
        if len(page_rows) < limit:
            # Some Oracle responses wrap all rows inside one requisitionList
            # item, so only stop here when there is no indication of more data.
            has_more = bool(payload.get("hasMore")) if isinstance(payload, dict) else False
            if not has_more:
                break

    out = []
    seen = set()
    for row in rows:
        try:
            j = _oracle_job(src, origin, site, row)
            if j and j.id not in seen:
                seen.add(j.id)
                out.append(j)
        except Exception:
            # One stale or malformed Oracle requisition must not abort employer.
            continue
    return out


def _paycom_parts(url):
    """Return (origin, clientkey) for public Paycom ATS URLs."""
    p = urlparse(url)
    q = parse_qs(p.query)
    ck = clean((q.get("clientkey") or q.get("clientKey") or [""])[0])
    if not ck:
        m = re.search(r"[?&]clientkey=([A-F0-9]+)", url, re.I)
        if m:
            ck = m.group(1)
    if not ck:
        return None
    return f"{p.scheme or 'https'}://{p.netloc}", ck


def _paycom_date_from_text(raw):
    s = html.unescape(raw or "").replace("\\/", "/")
    patterns = [
        r"(?:Posted|Date Posted|Posting Date)\s*:?\s*"
        r"([A-Za-z]+\s+\d{1,2},\s+20\d{2}|\d{1,2}/\d{1,2}/20\d{2}|\d{4}-\d{2}-\d{2})",
        r'["\'](?:datePosted|postedDate|postingDate|createdDate)["\']\s*:\s*["\']([^"\']+)["\']',
    ]
    for pat in patterns:
        for m in re.finditer(pat, s, re.I):
            d = pdate(strip_html(m.group(1)))
            if d:
                return d
    return None


def _paycom_job_links(base_url, raw):
    """Recover real Paycom job-detail links from HTML/scripts."""
    raw2 = html.unescape(raw or "").replace("\\/", "/")
    out = set()

    # Common Paycom detail/link shapes.
    pats = [
        r'https?://[^"\'<>\s]+paycomonline\.net[^"\'<>\s]+',
        r'/(?:v4/)?ats/web\.php/jobs/ViewJobDetails\?[^"\'<>\s]+',
        r'/(?:v4/)?ats/web\.php/jobs\?[^"\'<>\s]*(?:job|jpt|id)=[^"\'<>\s&]+[^"\'<>\s]*',
        r'/(?:v4/)?ats/web\.php/portal/[A-F0-9]{16,64}/jobs/[A-Z0-9_-]+(?:\?[^"\'<>\s]*)?',
    ]

    for pat in pats:
        for m in re.finditer(pat, raw2, re.I):
            u = urljoin(base_url, m.group(0))
            if "paycomonline.net" in urlparse(u).netloc.lower():
                out.add(u.split("#",1)[0])

    return out


def _paycom_detail(src, url, raw):
    # Prefer schema.org when present.
    j = _job_from_detail(src, url, raw)
    if j:
        return j

    soup = BeautifulSoup(raw, "html.parser")
    pd = _paycom_date_from_text(raw)
    if not pd or pd < CUTOFF:
        return None

    h1 = soup.find("h1")
    title = clean(h1.get_text(" ") if h1 else "")
    if not title:
        title_node = soup.find(attrs={"class": re.compile(r"(job.?title|position.?title|title)", re.I)})
        title = clean(title_node.get_text(" ") if title_node else "")
    if not title:
        return None

    full_text = clean(soup.get_text(" "))
    loc = ""
    m = re.search(
        r"(?:Location|Job Location)\s*:?\s*([A-Za-z0-9 .,'\-/]+?)(?:\s{2,}|Department|Job Type|Category|$)",
        full_text,
        re.I,
    )
    if m:
        loc = clean(m.group(1))

    jid = ""
    q = parse_qs(urlparse(url).query)
    for k in ("job", "jobid", "jobId", "id", "jpt"):
        if q.get(k):
            jid = clean(q[k][0])
            break
    if not jid:
        m = re.search(r"\b(?:Job ID|Requisition)\s*:?\s*([A-Z0-9_-]{3,})", full_text, re.I)
        if m:
            jid = m.group(1)
    if not jid:
        jid = hashlib.sha1(url.encode()).hexdigest()[:16]

    main = (
        soup.find(attrs={"class": re.compile(r"(job.?description|job.?details|position.?details)", re.I)})
        or soup.find(id=re.compile(r"(job.?description|job.?details|position.?details)", re.I))
        or soup.find("main")
        or soup
    )
    desc = clean(main.get_text(" "))
    if len(desc) < 200:
        return None

    canonical = url.split("#",1)[0]
    return Job(
        jid,
        title,
        src["Company"],
        desc,
        pd,
        jobtype(title, full_text),
        category(title, desc, src["Industry"], src["Company"]),
        canonical,
        src["URL"],
        src["URL"],
        "",
        normalize_work_arrangement(desc, loc or full_text),
        loc,
        "",
        infer_country(loc or full_text, src["Company"], desc),
    )


def paycom(src):
    """Dedicated Paycom public ATS collector.

    Paycom boards are server-rendered enough to expose job links either as
    anchors or hydrated script URLs. Enumerate the board, follow bounded
    pagination, and parse each actual job-detail page. Posting dates must be
    explicit and within the MJR window.
    """
    parts = _paycom_parts(src["URL"])
    if not parts:
        return ats_html(src)

    origin, clientkey = parts
    start = src["URL"]

    queue = [start]
    seen_pages = set()
    details = set()

    while queue and len(seen_pages) < 80 and len(details) < 3000:
        page = queue.pop(0)
        key = page.rstrip("/")
        if key in seen_pages:
            continue
        seen_pages.add(key)

        r = req("GET", page)
        soup = BeautifulSoup(r.text, "html.parser")

        # Visible job links.
        for a in soup.find_all("a", href=True):
            h = urljoin(page, a["href"])
            hp = urlparse(h)
            if "paycomonline.net" not in hp.netloc.lower():
                continue

            q = parse_qs(hp.query)
            portal_job = re.search(
                r"/ats/web\.php/portal/([A-F0-9]{16,64})/jobs/[A-Z0-9_-]+/?$",
                hp.path,
                re.I,
            )
            if (
                "viewjobdetails" in hp.path.lower()
                or any(k.lower() in ("job", "jobid", "id", "jpt") for k in q)
                or (
                    portal_job
                    and portal_job.group(1).lower() == clientkey.lower()
                )
            ):
                details.add(h.split("#",1)[0])
                continue

            # Follow same-client listing/pagination links.
            hq = parse_qs(hp.query)
            hck = clean((hq.get("clientkey") or [""])[0])
            if hck and hck.lower() == clientkey.lower():
                if h.rstrip("/") not in seen_pages:
                    queue.append(h)

        # Hydrated/scripted links.
        details.update(_paycom_job_links(page, r.text))

        # Generic pagination controls constrained to Paycom/clientkey.
        for h in _listing_next_links(page, soup):
            hp = urlparse(h)
            if "paycomonline.net" not in hp.netloc.lower():
                continue
            hq = parse_qs(hp.query)
            hck = clean((hq.get("clientkey") or [""])[0])
            if hck and hck.lower() == clientkey.lower() and h.rstrip("/") not in seen_pages:
                queue.append(h)

    # The rendered shell embeds a session JWT for the portal search API.
    # Calling that API directly is reliable in CI even when browser hydration is blocked.
    try:
        jwt_match = re.search(r'"sessionJWT"\s*:\s*"([^"]+)"', r.text or "")
        if jwt_match:
            api_payload = {"skip": 0, "take": 100, "filtersForQuery": {"distanceFrom": 0, "workEnvironments": [], "positionTypes": [], "educationLevels": [], "categories": [], "travelTypes": [], "shiftTypes": [], "otherFilters": [], "keywordSearchText": "", "location": "", "sortOption": ""}}
            api_resp = req("POST", "https://portal-applicant-tracking.us-cent.paycomonline.net/api/ats/job-posting-previews/search", headers={"Authorization": "Bearer " + jwt_match.group(1), "Locale": "en-US", "Content-Type": "application/json"}, json=api_payload, timeout=30)
            previews = (api_resp.json() or {}).get("jobPostingPreviews") or []
            print(f"Paycom portal API returned {len(previews)} previews")
            for item in previews:
                jid = clean(str(item.get("jobId") or ""))
                if jid:
                    details.add(f"{origin}/v4/ats/web.php/portal/{clientkey}/jobs/{jid}")
    except Exception as api_exc:
        print(f"Paycom portal API error: {type(api_exc).__name__}: {api_exc}")

    # Modern Paycom boards render job cards client-side after redirecting the
    # legacy listing URL to /portal/<clientkey>/career-page. If the initial
    # HTML has no anchors, use the already-supported Playwright dependency to
    # enumerate the rendered portal links, then parse them through the normal
    # detail path below.
    if (not any(re.search(r"/ats/web\.php/portal/[A-F0-9]{16,64}/jobs/[A-Z0-9_-]+/?$", urlparse(u).path, re.I) for u in details)) and sync_playwright is not None:
        try:
            with sync_playwright() as p:
                browser = p.chromium.launch(headless=True)
                page_obj = browser.new_page(
                    user_agent=(
                        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                        "AppleWebKit/537.36 (KHTML, like Gecko) "
                        "Chrome/152.0.0.0 Safari/537.36"
                    )
                )
                page_obj.goto(f"{origin}/v4/ats/web.php/portal/{clientkey}/career-page", wait_until="domcontentloaded", timeout=60000)
                try:
                    page_obj.wait_for_load_state("networkidle", timeout=20000)
                except Exception:
                    page_obj.wait_for_timeout(12000)
                hrefs = []
                for frame in page_obj.frames:
                    try:
                        hrefs.extend(frame.locator("a[href]").evaluate_all(
                            "els => els.map(e => e.href)"
                        ))
                    except Exception:
                        continue
                print(f"Paycom rendered fallback: {len(hrefs)} anchors across {len(page_obj.frames)} frames")
                for href in hrefs:
                    hp = urlparse(href)
                    m = re.search(
                        r"/ats/web\\.php/portal/([A-F0-9]{16,64})/jobs/[A-Z0-9_-]+/?$",
                        hp.path,
                        re.I,
                    )
                    if m and m.group(1).lower() == clientkey.lower():
                        details.add(href.split("#", 1)[0])
                browser.close()
        except Exception:
            pass

    out = []
    seen_ids = set()
    for url in sorted(details):
        try:
            rr = req("GET", url)
            j = _paycom_detail(src, url, rr.text)
            if j and j.id not in seen_ids:
                seen_ids.add(j.id)
                out.append(j)
        except Exception:
            continue
    return out


def betterteam_active_board(src):
    """Collect active Betterteam postings using a stable first-seen date.

    Betterteam employer boards expose active jobs and locations but commonly
    omit datePosted. For those pages, use the date already stored for the same
    canonical URL; only a genuinely new active URL receives TODAY once.
    """
    try:
        r = req("GET", src["URL"])
    except Exception:
        return []

    base = str(getattr(r, "url", "") or src["URL"])
    host = (urlparse(base).netloc or "").lower()
    soup = BeautifulSoup(r.text, "html.parser")
    detail_urls = set()

    for a in soup.find_all("a", href=True):
        h = urljoin(base, a["href"]).split("#", 1)[0]
        u = urlparse(h)
        if (u.netloc or "").lower() != host:
            continue
        path = u.path.strip("/")
        if not path:
            continue
        # Betterteam tenant jobs are root-level slugs. Exclude obvious utility
        # routes while requiring a job-like anchor label or slug.
        label = clean(a.get_text(" "))
        low = path.lower()
        if low in {"about", "contact", "privacy", "terms", "jobs", "careers"}:
            continue
        if label and label.lower() not in {"apply", "view", "learn more"}:
            detail_urls.add(h.rstrip("/"))

    st = load_state()
    out, seen = [], set()
    state_names = {
        "alabama":"AL","alaska":"AK","arizona":"AZ","arkansas":"AR","california":"CA",
        "colorado":"CO","connecticut":"CT","delaware":"DE","florida":"FL","georgia":"GA",
        "hawaii":"HI","idaho":"ID","illinois":"IL","indiana":"IN","iowa":"IA",
        "kansas":"KS","kentucky":"KY","louisiana":"LA","maine":"ME","maryland":"MD",
        "massachusetts":"MA","michigan":"MI","minnesota":"MN","mississippi":"MS",
        "missouri":"MO","montana":"MT","nebraska":"NE","nevada":"NV",
        "new hampshire":"NH","new jersey":"NJ","new mexico":"NM","new york":"NY",
        "north carolina":"NC","north dakota":"ND","ohio":"OH","oklahoma":"OK",
        "oregon":"OR","pennsylvania":"PA","rhode island":"RI","south carolina":"SC",
        "south dakota":"SD","tennessee":"TN","texas":"TX","utah":"UT","vermont":"VT",
        "virginia":"VA","washington":"WA","west virginia":"WV","wisconsin":"WI",
        "wyoming":"WY","district of columbia":"DC",
    }

    for url in sorted(detail_urls)[:100]:
        key = url.rstrip("/").lower()
        if key in seen:
            continue
        seen.add(key)
        try:
            rr = req("GET", url)
        except Exception:
            continue
        ss = BeautifulSoup(rr.text, "html.parser")
        text = clean(ss.get_text(" "))

        headings = [clean(x.get_text(" ")) for x in ss.find_all(["h1","h2","h3"])]
        headings = [x for x in headings if x and x.lower() != clean(src["Company"]).lower()]
        title = headings[0] if headings else ""
        if not title or title.lower() in {"about the job", "current positions"}:
            continue

        # Betterteam prints "City, State • Full-time" immediately under title.
        city = state = ""
        m = re.search(
            r"([A-Z][A-Za-z .'-]{1,60}),\s*([A-Z][A-Za-z ]{2,30})\s*[•·|]\s*"
            r"(Full[- ]?time|Part[- ]?time|Temporary|Contract|Internship)",
            text, re.I,
        )
        employment = ""
        if m:
            city = clean(m.group(1))
            region = clean(m.group(2))
            state = state_names.get(region.lower(), region.upper() if len(region) == 2 else "")
            employment = clean(m.group(3))

        main = ss.find("main") or ss.find("article") or ss
        desc = format_description(str(main))
        if len(strip_html(desc)) < 200:
            continue

        # Prefer a real source date if Betterteam adds one later.
        pd = None
        for jp in _jsonld_jobs(ss):
            pd = pdate(jp.get("datePosted") or "")
            if pd:
                break
        if not pd:
            stored = st.get(key, {}).get("job", {}) if isinstance(st.get(key), dict) else {}
            try:
                pd = date.fromisoformat(str(stored.get("date") or ""))
            except Exception:
                pd = TODAY

        jt = jobtype(title, employment + " " + text)
        out.append(Job(
            hashlib.sha1(url.encode()).hexdigest()[:16],
            title,
            src["Company"],
            desc,
            pd,
            jt,
            category(title, desc, src["Industry"], src["Company"]),
            url,
            src["URL"],
            src["URL"],
            "",
            normalize_work_arrangement(desc, ", ".join(x for x in [city, state] if x), title),
            city,
            state,
            infer_country(", ".join(x for x in [city, state] if x), src["Company"], desc),
        ))
    return out



def jazzhr_active_board(src):
    """Collect an actively enumerated ApplyToJob/JazzHR board.

    Explicit source dates win. If JazzHR omits a posting date, reuse the
    canonical URL's stored first-seen date; only a genuinely new active URL
    receives TODAY once. This never refreshes an evergreen opening daily.
    """
    start = clean(src.get("URL", ""))
    if not start:
        return []
    try:
        r = req("GET", start)
    except Exception:
        return []

    final = str(getattr(r, "url", "") or start)
    soup = BeautifulSoup(r.text, "html.parser")
    host = (urlparse(final).netloc or "").lower()
    links = []
    for a in soup.find_all("a", href=True):
        h = urljoin(final, a["href"]).split("#", 1)[0]
        if (urlparse(h).netloc or "").lower() != host:
            continue
        path = urlparse(h).path or ""
        # JazzHR boards use both /apply/<id>/<slug> and /apply/<id> forms.
        # Require a non-empty identifier after /apply/ but exclude the board root.
        if re.match(r"^/apply/[^/]+(?:/.*)?/?$", path, re.I):
            if path.rstrip("/").lower() != "/apply":
                links.append(h)
    links = list(dict.fromkeys(links))

    st = load_state()
    out = []
    for url in links[:500]:
        key = url.rstrip("/").lower()
        try:
            rr = req("GET", url)
        except Exception:
            continue
        raw = rr.text
        ss = BeautifulSoup(raw, "html.parser")
        txt = clean(ss.get_text(" "))

        # Use the normal detail parser whenever the page exposes a qualifying
        # source date.
        j = _job_from_detail(src, url, raw)
        if j:
            # Beasley is radio-first. Apply this even when the generic
            # structured-detail parser succeeds; the old early return bypassed it.
            if clean(src.get("Company", "")).lower() == "beasley media group":
                probe_text = (j.title + " " + strip_html(j.description)[:1200]).lower()
                radio_terms = (
                    "program director", "programming", "on-air", "on air",
                    "air talent", "host", "promotion", "producer",
                    "board operator", "street team",
                )
                sales_terms = (
                    "sales", "account executive", "market manager", "general manager",
                )
                if any(term in probe_text for term in radio_terms):
                    if not any(term in j.title.lower() for term in sales_terms):
                        j.category = "Radio"
                if "chief engineer" in j.title.lower():
                    j.category = "Engineering"
            out.append(j)
            continue

        pd = _direct_board_date(raw)
        if not pd:
            stored = st.get(key, {}).get("job", {}) if isinstance(st.get(key), dict) else {}
            try:
                pd = date.fromisoformat(str(stored.get("date") or ""))
            except Exception:
                pd = TODAY

        h1 = ss.find("h1")
        title = clean(h1.get_text(" ") if h1 else "")
        if not title:
            # JazzHR pages can put the role in og:title/page title.
            og = ss.find("meta", attrs={"property": "og:title"})
            title = clean(og.get("content") if og else "")
        if not title and ss.title:
            title = clean(ss.title.get_text(" "))
            title = re.sub(r"\s*[-|]\s*(?:Beasley Media Group|Career Page).*$", "", title, flags=re.I)

        # JazzHR detail pages vary: the first matching "job" div can be
        # only a short header or metadata panel. Choose the largest substantive
        # posting container so live roles with a separate description section
        # are not silently discarded.
        main_candidates = ss.find_all(["main", "article"])
        main_candidates.extend(
            ss.find_all("div", class_=re.compile(r"(job|description|posting)", re.I))
        )
        main_candidates = list(dict.fromkeys(main_candidates))
        main = max(
            main_candidates,
            key=lambda node: len(clean(node.get_text(" "))),
            default=ss,
        )
        desc = format_description(str(main))
        plain = clean(main.get_text(" "))
        title = _clean_import_title(title, src["Company"], str(main))
        if _generic_job_title(title, src["Company"]):
            og = ss.find("meta", attrs={"property": "og:title"})
            alt = clean(og.get("content", "")) if og else ""
            if alt and not _generic_job_title(alt, src["Company"]):
                title = _clean_import_title(alt, src["Company"], str(main))
        if not title or len(strip_html(desc)) < 200:
            continue

        jt = jobtype(title, txt)
        probe = Job("", title, src["Company"], desc, pd, jt, "", url,
                    src["URL"], src["URL"], "", "", "", "")
        if not job_is_fresh(probe):
            continue

        city = state = ""
        loc = ""
        m = re.search(r"\b([A-Z][A-Za-z .'-]+),\s*([A-Z]{2})\b", txt)
        if m:
            city, state = clean(m.group(1)), m.group(2)
            loc = city + ", " + state

        cat = category(title, plain, src["Industry"], src["Company"])
        if clean(src.get("Company", "")).lower() == "beasley media group":
            if re.search(r"\b(program(?:ming)?|program director|on[- ]?air|air talent|host|promotions?|producer|board operator)\b", title + " " + plain[:1200], re.I):
                if not re.search(r"\b(sales|account executive|market manager|general manager)\b", title, re.I):
                    cat = "Radio"
        out.append(Job(
            hashlib.sha1(key.encode()).hexdigest()[:16],
            title, src["Company"], desc, pd, jt, cat,
            url, src["URL"], src["URL"], "",
            normalize_work_arrangement(txt, loc), city, state, "US",
        ))

    print(f"JazzHR active board {src['Company']}: enumerated={len(links)} parsed={len(out)}")
    return out


def ats_html(src):
    """Enhanced multi-ATS public-page adapter.

    Enumerates job-detail URLs from anchors, script/application state, JSON-LD,
    and server-side pagination. It deliberately keeps the final apply URL on
    the actual discovered job-detail page and still requires a qualifying
    recent posting date when the detail page is parsed.
    """
    family = _ats_family(src)
    patterns = ATS_JOB_HINTS.get(family, [])
    if not patterns:
        return generic(src)

    start = src["URL"]
    start_host = (urlparse(start).netloc or "").lower()
    queue = [start]
    seen_pages = set()
    job_links = set()

    while queue and len(seen_pages) < 40 and len(job_links) < 2000:
        page = queue.pop(0)
        key = page.rstrip("/")
        if key in seen_pages:
            continue
        seen_pages.add(key)

        r = req("GET", page)
        soup = BeautifulSoup(r.text, "html.parser")

        # Some source rows are already a job detail.
        if any(re.search(p, page, re.I) for p in patterns):
            job_links.add(page)

        # Normal links. Permit a same-host URL or another recognized ATS host;
        # company career sites frequently redirect/link to a separate ATS host.
        for a in soup.find_all("a", href=True):
            h = urljoin(page, a["href"])
            host = (urlparse(h).netloc or "").lower()
            if any(re.search(p, h, re.I) for p in patterns):
                if host == start_host or _known_ats_url(h):
                    job_links.add(h)
                    continue

        # URLs inside script state / hydrated JSON.
        for h in _candidate_urls_from_text(page, r.text, patterns):
            host = (urlparse(h).netloc or "").lower()
            if host == start_host or _known_ats_url(h):
                job_links.add(h)

        # JSON-LD often exposes the canonical detail URL even when the visible
        # listing is rendered client-side.
        for jp in _jsonld_jobs(soup):
            h = clean(jp.get("url") or jp.get("sameAs") or "")
            if h:
                h = urljoin(page, h)
                if any(re.search(p, h, re.I) for p in patterns) or _known_ats_url(h):
                    job_links.add(h)

        # Follow bounded pagination/search result pages.
        for h in _listing_next_links(page, soup):
            host = (urlparse(h).netloc or "").lower()
            if host == start_host and h.rstrip("/") not in seen_pages:
                queue.append(h)

    out = []
    seen_job_urls = set()
    for url in list(job_links)[:2000]:
        canon = url.split("#", 1)[0]
        if canon in seen_job_urls:
            continue
        seen_job_urls.add(canon)
        try:
            rr = req("GET", canon)
            j = _job_from_detail(src, canon, rr.text)
            if j:
                out.append(j)
        except Exception:
            continue

    return out


def federated_media(src):
    """Federated Media job fallback using its WordPress job-listing content.

    Their public careers landing page can redirect inconsistently, while actual
    job posts live under /job/{slug}/. Try WordPress REST and feeds first,
    preserving only explicit recent postings.
    """
    bases = [
        "https://federatedmedia.com",
        "https://www.federatedmedia.com",
    ]
    detail_urls = set()
    rss_dates = {}

    # WP Job Manager commonly exposes a job_listing post type.
    api_paths = [
        "/wp-json/wp/v2/job_listing?per_page=100&page=1",
        "/wp-json/wp/v2/jobs?per_page=100&page=1",
    ]

    for base in bases:
        for api_path in api_paths:
            try:
                r = req("GET", base + api_path)
                data = r.json()
                if not isinstance(data, list):
                    continue
                for item in data:
                    if not isinstance(item, dict):
                        continue
                    link = clean(str(item.get("link") or ""))
                    if link and "/job/" in link:
                        detail_urls.add(link)
            except Exception:
                pass

        # RSS/feed fallback.
        for feed_url in (
            base + "/feed/?post_type=job_listing",
            base + "/careers/feed/",
            base + "/?feed=job_feed&job_types=full-time%2Cinternship%2Cpart-time%2Ctemporary&search_location&job_categories&search_keywords&author",
        ):
            try:
                r = req("GET", feed_url)
                feed_text = r.text or ""
                raw = html.unescape(feed_text)
                try:
                    feed_root = ET.fromstring(feed_text)
                    for item in feed_root.findall(".//item"):
                        link = clean(item.findtext("link") or "")
                        if not link or "/job/" not in link.lower():
                            continue
                        detail_urls.add(link)
                        pub_date = clean(item.findtext("pubDate") or "")
                        if pub_date:
                            try:
                                rss_dates[link] = dtparser.parse(pub_date).date()
                            except Exception:
                                pass
                except Exception:
                    pass
                for m in re.finditer(r"https?://[^<\"'\s]+/job/[^<\"'\s]+", raw, re.I):
                    detail_urls.add(m.group(0).rstrip(".,)"))
            except Exception:
                pass

    out = []
    seen = set()
    for url in sorted(detail_urls):
        try:
            rr = req("GET", url)
            soup = BeautifulSoup(rr.text, "html.parser")
            txt = clean(soup.get_text(" "))

            # Prefer schema.org JobPosting if provided.
            j = _job_from_detail(src, url, rr.text)
            if j:
                if not j.date:
                    j.date = rss_dates.get(url)
                if j.url not in seen and job_is_fresh(j):
                    seen.add(j.url)
                    out.append(j)
                continue

            pd = rss_dates.get(url)
            m = re.search(
                r"(?:Posted|Date Posted|Posted Date)\s*:?\s*"
                r"([A-Za-z]+\s+\d{1,2},\s+20\d{2}|"
                r"\d{1,2}/\d{1,2}/20\d{2}|"
                r"\d+\s+days?\s+ago|today|yesterday)",
                txt,
                re.I,
            )
            if m:
                pd = pdate(m.group(1))
            if not pd or pd < CUTOFF:
                continue

            h1 = soup.find("h1")
            title = clean(h1.get_text(" ") if h1 else "")
            main = soup.find("main") or soup.find("article") or soup
            desc = clean(main.get_text(" "))
            if not title or len(desc) < 250:
                continue

            loc = ""
            mloc = re.search(
                r"(?:Location|Job Location)\s*:?\s*"
                r"([A-Za-z .,'/-]+?)(?:\s+Posted|\s+Full Time|\s+Part Time|$)",
                txt,
                re.I,
            )
            if mloc:
                loc = clean(mloc.group(1))

            jid = hashlib.sha1(url.encode()).hexdigest()[:16]
            job = Job(
                jid,
                title,
                src["Company"],
                desc,
                pd,
                jobtype(title, txt),
                category(title, desc, src["Industry"], src["Company"]),
                url,
                src["URL"],
                src["URL"],
                "",
                normalize_work_arrangement(desc, loc or txt),
                loc,
                "",
                infer_country(loc or txt, src["Company"], desc),
            )
            if not job_is_fresh(job):
                continue
            out.append(job)
            seen.add(url)
        except Exception:
            continue

    return out



def bmg_careers(src):
    """Collect only the openings BMG currently links from its careers page."""
    start = clean(src.get("URL", ""))
    if not start:
        return []
    try:
        response = req("GET", start)
    except Exception as exc:
        print(f"BMG careers listing failed: {type(exc).__name__}: {exc}")
        return []

    soup = BeautifulSoup(response.text, "html.parser")
    detail_urls = set()
    for anchor in soup.find_all("a", href=True):
        url = urljoin(start, anchor["href"]).split("#", 1)[0]
        parsed = urlparse(url)
        if (
            parsed.netloc.lower().removeprefix("www.") == "careers-concord.icims.com"
            and re.search(r"/jobs/\d+/", parsed.path, re.I)
        ):
            detail_urls.add(url)

    out = []
    for url in sorted(detail_urls):
        try:
            detail = req("GET", url)
            job = _job_from_detail(src, str(getattr(detail, "url", "") or url), detail.text)
            if not job:
                continue
            job.company_website = start
            out.append(job)
        except Exception:
            continue

    PUBLIC_BOARD_ENUMERATION[clean(src["Company"]).lower()] = len(detail_urls)
    print(f"BMG official careers links: enumerated={len(detail_urls)} collected={len(out)}")
    return out


def adams_radio_group(src):
    """Collect Adams Radio Group's dated WordPress career posts."""
    start = src["URL"]
    detail_urls = set()
    try:
        r = req("GET", start)
        soup = BeautifulSoup(r.text, "html.parser")
        for a in soup.find_all("a", href=True):
            url = urljoin(start, a["href"]).split("#", 1)[0]
            if re.search(r"/20\d{2}/\d{1,2}/\d{1,2}/[^/]+/?$", url):
                detail_urls.add(url)
    except Exception as e:
        print(f"Adams Radio careers listing failed: {type(e).__name__}")

    # The careers page is WordPress-based; its public feed can expose posts
    # when the landing page omits a link from the server-rendered HTML.
    for feed_url in (urljoin(start, "/feed/"),):
        try:
            raw = req("GET", feed_url).text or ""
            for match in re.finditer(r"https?://[^/<\s\"']+/20\d{2}/\d{1,2}/\d{1,2}/[^<\s\"']+", raw, re.I):
                detail_urls.add(html.unescape(match.group(0)).rstrip(".,)"))
        except Exception:
            pass

    out, seen = [], set()
    for url in sorted(detail_urls):
        try:
            rr = req("GET", url)
            soup = BeautifulSoup(rr.text, "html.parser")
            job = _job_from_detail(src, url, rr.text)
            if job:
                if job.url not in seen:
                    seen.add(job.url)
                    out.append(job)
                continue

            article = soup.find("article") or soup.find("main") or soup
            text = clean(article.get_text(" "))
            title_node = article.find("h1") or soup.find("h1")
            title = clean(title_node.get_text(" ") if title_node else "")
            if not title or len(text) < 250:
                continue

            date_value = ""
            for candidate in (
                soup.find("meta", property="article:published_time"),
                soup.find("meta", attrs={"name": "date"}),
                soup.find("time", attrs={"datetime": True}),
            ):
                if candidate:
                    date_value = candidate.get("content") or candidate.get("datetime") or candidate.get_text(" ")
                    if date_value:
                        break
            pd = pdate(date_value) if date_value else None
            if not pd:
                m = re.search(r"\b([A-Za-z]+\s+\d{1,2},\s+20\d{2})\b", text[:6000])
                pd = pdate(m.group(1)) if m else None
            # Socast WordPress permalinks include the publication date even when
            # the rendered page omits machine-readable date metadata.
            if not pd:
                path_date = re.search(r"/(20\d{2})/(\d{1,2})/(\d{1,2})/", url)
                if path_date:
                    pd = pdate("-".join(path_date.groups()))
            if not pd or (pd < CUTOFF and clean(src.get("Company", "")).casefold() not in LIVE_JOB_BOARD_COMPANIES):
                continue

            loc_match = re.search(r"\b([A-Z][A-Z .'-]+,\s*[A-Z]{2})\b", text[:700])
            loc = clean(loc_match.group(1).title()) if loc_match else ""
            desc = clean(article.get_text(" ", strip=True))
            jid = hashlib.sha1(url.encode()).hexdigest()[:16]
            out.append(Job(
                jid, title, src["Company"], desc, pd, jobtype(title, desc),
                category(title, desc, src["Industry"], src["Company"]),
                url, url, start, "",
                normalize_work_arrangement(desc, loc or text), loc, "",
                infer_country(loc or text, src["Company"], desc),
            ))
            seen.add(url)
        except Exception:
            continue

    print(f"Adams Radio careers: details={len(detail_urls)} fresh={len(out)}")
    return out


def connoisseur_media(src):
    """Direct collector for Connoisseur Media's current WordPress careers site.

    The employer now publishes openings at /career-opportunity/ with individual
    /career-opportunity/{slug}/ detail/application pages. These pages are the
    canonical application destinations, so do not route applicants through an
    obsolete third-party ATS URL.
    """
    listing_urls = [
        "https://connoisseurmedia.com/career-opportunity/",
        "https://connoisseurmedia.com/careers/",
    ]

    detail_urls = set()

    for listing_url in listing_urls:
        try:
            r = req("GET", listing_url)
            soup = BeautifulSoup(r.text, "html.parser")

            for a in soup.find_all("a", href=True):
                h = urljoin(listing_url, a["href"])
                hp = urlparse(h)
                if hp.netloc.lower().replace("www.", "") != "connoisseurmedia.com":
                    continue
                path = hp.path.rstrip("/") + "/"
                if path.startswith("/career-opportunity/") and path != "/career-opportunity/":
                    detail_urls.add(h.split("#", 1)[0])

            # WordPress/script state can contain cards not rendered as anchors.
            raw = html.unescape(r.text or "").replace("\\/", "/")
            for m in re.finditer(
                r'https?://(?:www\.)?connoisseurmedia\.com/career-opportunity/[^"\'<>\s?#]+/?',
                raw,
                re.I,
            ):
                h = m.group(0)
                if h.rstrip("/") != "https://connoisseurmedia.com/career-opportunity":
                    detail_urls.add(h)
        except Exception:
            continue

    out = []
    seen = set()

    for url in sorted(detail_urls):
        try:
            rr = req("GET", url)
            soup = BeautifulSoup(rr.text, "html.parser")
            txt = clean(soup.get_text(" "))

            h1 = soup.find("h1")
            title = clean(h1.get_text(" ") if h1 else "")
            if not title:
                continue

            # Do not infer a posting date from unrelated page/news timestamps.
            # First prefer JobPosting JSON-LD if the employer publishes one.
            schema_job = _job_from_detail(src, url, rr.text)
            if schema_job:
                if schema_job.date >= CUTOFF and schema_job.url not in seen:
                    seen.add(schema_job.url)
                    out.append(schema_job)
                continue

            pd = None

            # Look only for explicit job-posting date labels in visible text.
            patterns = [
                r"(?:Date Posted|Posted Date|Posted)\s*:?\s*"
                r"([A-Za-z]+\s+\d{1,2},\s+20\d{2})",
                r"(?:Date Posted|Posted Date|Posted)\s*:?\s*"
                r"(\d{1,2}/\d{1,2}/20\d{2})",
                r"(?:Date Posted|Posted Date|Posted)\s*:?\s*"
                r"(20\d{2}-\d{2}-\d{2})",
            ]
            for pat in patterns:
                m = re.search(pat, txt, re.I)
                if m:
                    pd = pdate(m.group(1))
                    if pd:
                        break

            # WordPress may expose the actual publish date in article metadata.
            # Accept it only when this is clearly a career-opportunity post.
            if not pd:
                for meta in soup.find_all("meta"):
                    prop = (meta.get("property") or meta.get("name") or "").lower()
                    if prop in {
                        "article:published_time",
                        "date",
                        "datepublished",
                    }:
                        d = pdate(meta.get("content") or "")
                        if d:
                            pd = d
                            break

            if not pd or pd < CUTOFF:
                continue

            # Prefer the central content area and strip application boilerplate
            # only by choosing the article/main container, not by truncating text.
            main = (
                soup.find("main")
                or soup.find("article")
                or soup.find(attrs={"class": re.compile(r"(entry-content|post-content|job-content)", re.I)})
                or soup
            )
            desc = clean(main.get_text(" "))
            if len(desc) < 250:
                continue

            # Infer location only from explicit location labels when available.
            loc = ""
            for pat in (
                r"(?:Job Location|Location)\s*:?\s*([A-Za-z0-9 .,'/\-&]+?)(?=\s+(?:Job Type|Employment Type|Category|Apply|Description)\b|$)",
                r"\b([A-Z][A-Za-z .'-]+,\s*[A-Z]{2})\b",
            ):
                m = re.search(pat, txt)
                if m:
                    loc = clean(m.group(1))
                    break

            # The page itself contains "Apply for this position", so the detail
            # URL is also the live application URL.
            canonical = url.split("#", 1)[0]
            jid = hashlib.sha1(canonical.encode()).hexdigest()[:16]

            out.append(
                Job(
                    jid,
                    title,
                    src["Company"],
                    desc,
                    pd,
                    jobtype(title, txt),
                    category(title, desc, src["Industry"], src["Company"]),
                    canonical,
                    canonical,
                    "https://connoisseurmedia.com/",
                    "",
                    normalize_work_arrangement(desc, loc or txt),
                    loc,
                    "",
                    infer_country(loc or txt, src["Company"], desc),
                )
            )
            seen.add(canonical)

        except Exception:
            continue

    return out


def _isolved_parts(url):
    """Return (origin, company slug) for common iSolved Hire URLs."""
    p = urlparse(url)
    host = p.netloc.lower()
    parts = [x for x in p.path.split("/") if x]

    # Common patterns:
    # https://jobs.ourcareerpages.com/job/...  (iSolved legacy)
    # https://recruiting2.ultipro... is not iSolved and should not match.
    if "ourcareerpages.com" in host:
        slug = ""
        q = parse_qs(p.query)
        for key in ("ccp", "company", "client", "cid"):
            if q.get(key):
                slug = clean(q[key][0])
                break
        return f"{p.scheme or 'https'}://{p.netloc}", slug

    if "isolvedhire.com" in host or "isolved.com" in host:
        slug = parts[0] if parts else ""
        return f"{p.scheme or 'https'}://{p.netloc}", slug

    return None


def _isolved_date(raw):
    s = html.unescape(raw or "").replace("\\/", "/")
    for pat in (
        r"(?:Posted|Date Posted|Posting Date)\s*:?\s*"
        r"([A-Za-z]+\s+\d{1,2},\s+20\d{2})",
        r"(?:Posted|Date Posted|Posting Date)\s*:?\s*"
        r"(\d{1,2}/\d{1,2}/20\d{2})",
        r'["\'](?:datePosted|postedDate|postingDate)["\']\s*:\s*["\']([^"\']+)["\']',
    ):
        m = re.search(pat, s, re.I)
        if m:
            d = pdate(strip_html(m.group(1)))
            if d:
                return d
    return None


def _isolved_job_links(base_url, raw):
    raw2 = html.unescape(raw or "").replace("\\/", "/")
    out = set()
    patterns = [
        r'https?://[^"\'<>\s]+ourcareerpages\.com/job/[^"\'<>\s]+',
        r'https?://[^"\'<>\s]+isolvedhire\.com/[^"\'<>\s]+',
        r'/job/[^"\'<>\s]+',
        # iSolved Hire's embedded boards use numbered HTML detail pages,
        # e.g. /iframe/767/1879417.html, rather than /job/<slug> URLs.
        r'(?:https?://[^"\'<>\s]+isolvedhire\.com)?/iframe/\d+/\d+\.html(?:\?[^"\'<>\s]*)?',
    ]
    for pat in patterns:
        for m in re.finditer(pat, raw2, re.I):
            u = urljoin(base_url, m.group(0))
            host = urlparse(u).netloc.lower()
            if "ourcareerpages.com" in host or "isolvedhire.com" in host:
                out.add(u.split("#",1)[0])
    return out


def _isolved_detail(src, url, raw, allow_undated_current_listing=False):
    # Prefer structured JobPosting when available.
    j = _job_from_detail(src, url, raw)
    if j:
        return j

    soup = BeautifulSoup(raw, "html.parser")
    txt = clean(soup.get_text(" "))

    pd = _isolved_date(raw)
    # Some iSolved current-list boards omit post dates. Only assign the crawl
    # date when this detail was explicitly linked from a live "Current Job
    # Listings" page, which is an affirmative active-status signal.
    if allow_undated_current_listing and (not pd or pd < CUTOFF):
        # The live current listings board is the active status signal; detail pages may retain old dates.
        pd = TODAY
    if not pd or pd < CUTOFF:
        return None

    h1 = soup.find("h1")
    title = clean(h1.get_text(" ") if h1 else "")
    if not title:
        node = soup.find(attrs={"class": re.compile(r"(job.?title|position.?title)", re.I)})
        title = clean(node.get_text(" ") if node else "")
    if not title and soup.title:
        title = clean(soup.title.get_text(" "))
        title = re.sub(r"\s*[-|]\s*(?:Zimmer Communications )?Jobs?\s*$", "", title, flags=re.I)
    if not title:
        return None

    main = (
        soup.find(attrs={"class": re.compile(r"(job.?description|job.?details|position.?details)", re.I)})
        or soup.find("main")
        or soup.find("article")
        or soup
    )
    desc = clean(main.get_text(" "))
    if len(desc) < 200:
        return None

    loc = ""
    for pat in (
        r"(?:Location|Job Location)\s*:?\s*([A-Za-z0-9 .,'/\-&]+?)(?=\s+(?:Job Type|Employment Type|Category|Department|Posted|$))",
        r"\b([A-Z][A-Za-z .'-]+,\s*[A-Z]{2})\b",
    ):
        m = re.search(pat, txt)
        if m:
            loc = clean(m.group(1))
            break

    jid = ""
    q = parse_qs(urlparse(url).query)
    for k in ("jobid", "jobId", "id", "job"):
        if q.get(k):
            jid = clean(q[k][0])
            break
    if not jid:
        m = re.search(r"/job/([^/?#]+)", url, re.I)
        if m:
            jid = clean(m.group(1))
    if not jid:
        m = re.search(r"/iframe/\d+/(\d+)\.html$", url, re.I)
        if m:
            jid = clean(m.group(1))
    if not jid:
        jid = hashlib.sha1(url.encode()).hexdigest()[:16]

    canonical = url.split("#",1)[0]

    return Job(
        jid,
        title,
        src["Company"],
        desc,
        pd,
        jobtype(title, txt),
        category(title, desc, src["Industry"], src["Company"]),
        canonical,
        src["URL"],
        src["URL"],
        "",
        normalize_work_arrangement(desc, loc or txt),
        loc,
        "",
        infer_country(loc or txt, src["Company"], desc),
    )


def isolved(src):
    """Dedicated iSolved/OurCareerPages collector.

    Enumerates public job-detail URLs from listing pages and embedded state,
    follows same-host pagination, and only emits jobs with an explicit posting
    date inside the MJR window.
    """
    parts = _isolved_parts(src["URL"])
    if not parts:
        return ats_html(src)

    origin, slug = parts
    queue = [src["URL"]]
    seen_pages = set()
    details = set()
    current_listing_details = set()

    while queue and len(seen_pages) < 80 and len(details) < 2500:
        page = queue.pop(0)
        key = page.rstrip("/")
        if key in seen_pages:
            continue
        seen_pages.add(key)

        r = req("GET", page)
        soup = BeautifulSoup(r.text, "html.parser")

        # Visible detail links.
        page_text = clean(soup.get_text(" "))
        is_current_listing = bool(
            re.search(r"Current Job Listings", page_text, re.I)
            and re.search(r"current openings", page_text, re.I)
        )
        for a in soup.find_all("a", href=True):
            h = urljoin(page, a["href"])
            hp = urlparse(h)
            host = hp.netloc.lower()
            if not ("ourcareerpages.com" in host or "isolvedhire.com" in host):
                continue

            is_iframe_detail = bool(re.search(r"/iframe/\d+/\d+\.html$", hp.path, re.I))
            if "/job/" in hp.path.lower() or is_iframe_detail:
                detail_url = h.split("#",1)[0]
                details.add(detail_url)
                if is_current_listing:
                    current_listing_details.add(detail_url)
                continue

            # Follow listing/pagination links on same platform.
            hp2 = urlparse(h)
            if (
                "admin.isolvedhire.com" in hp2.netloc.lower()
                or hp2.path.lower().startswith("/help")
                or "/help/" in hp2.path.lower()
            ):
                continue
            if h.rstrip("/") not in seen_pages:
                queue.append(h)

        details.update(_isolved_job_links(page, r.text))

        for h in _listing_next_links(page, soup):
            hp = urlparse(h)
            host = hp.netloc.lower()
            if (
                ("ourcareerpages.com" in host or "isolvedhire.com" in host)
                and "admin.isolvedhire.com" not in host
                and not hp.path.lower().startswith("/help")
                and "/help/" not in hp.path.lower()
                and h.rstrip("/") not in seen_pages
            ):
                queue.append(h)

    PUBLIC_BOARD_ENUMERATION[clean(src["Company"]).lower()] = len(details)

    out = []
    seen_ids = set()
    for detail_index, url in enumerate(sorted(details)):
        try:
            rr = req("GET", url)
            final_url = str(getattr(rr, "url", "") or url)
            fu = urlparse(final_url)
            if (
                "admin.isolvedhire.com" in fu.netloc.lower()
                or fu.path.lower().startswith("/help")
                or "/help/" in fu.path.lower()
            ):
                continue
            j = _isolved_detail(
                src,
                final_url,
                rr.text,
                allow_undated_current_listing=final_url.split("#", 1)[0] in current_listing_details,
            )
            if j and j.id not in seen_ids:
                seen_ids.add(j.id)
                out.append(j)
        except Exception:
            continue

    return out


BATCH_DIRECT_COMPANIES = {
    "rogers sports & media",
    "cumulus media",
    "bmi",
    "associated press (ap)",
    "christian music broadcasters (cmb)",
    "blackburn media",
}


def _direct_board_date(raw):
    """Find only explicit job posting dates from public job pages."""
    s = html.unescape(raw or "").replace("\\/", "/")
    patterns = [
        r"(?:Date Posted|Posted Date|Posted|Posting Date)\s*:?\s*"
        r"([A-Za-z]+\s+\d{1,2},\s+20\d{2})",
        r"(?:Date Posted|Posted Date|Posted|Posting Date)\s*:?\s*"
        r"(\d{1,2}/\d{1,2}/20\d{2})",
        r"(?:Date Posted|Posted Date|Posted|Posting Date)\s*:?\s*"
        r"(20\d{2}-\d{2}-\d{2})",
        r'["\']datePosted["\']\s*:\s*["\']([^"\']+)["\']',
    ]
    for pat in patterns:
        for m in re.finditer(pat, s, re.I):
            d = pdate(strip_html(m.group(1)))
            if d:
                return d

    soup = BeautifulSoup(raw or "", "html.parser")
    for attrs in (
        {"property": "article:published_time"},
        {"name": "datePublished"},
        {"property": "datePublished"},
    ):
        node = soup.find("meta", attrs=attrs)
        if node and node.get("content"):
            d = pdate(node["content"])
            if d:
                return d
    for node in soup.find_all("time"):
        d = pdate(node.get("datetime") or node.get_text(" "))
        if d:
            return d
    return None


def _direct_board_candidate_links(base_url, raw):
    """Extract likely individual job URLs from anchors and embedded state."""
    soup = BeautifulSoup(raw or "", "html.parser")
    base_host = urlparse(base_url).netloc.lower().replace("www.", "")
    out = set()

    job_patterns = (
        r"/job/", r"/jobs/", r"/job-detail", r"/jobdetails",
        r"/career-opportunity/", r"/positions?/", r"/opportunity/",
        r"/job-openings?/", r"/careers/jobs/",
        r"/(?:uncategorized|careers)/20[0-9]{2}/[0-9]{1,2}/",
    )

    for a in soup.find_all("a", href=True):
        h = urljoin(base_url, a["href"])
        p = urlparse(h)
        host = p.netloc.lower().replace("www.", "")
        if not host:
            continue

        # Allow same employer host and known recruiting hosts linked from it.
        same = host == base_host
        known = any(x in host for x in (
            "successfactors.com",
            "phenompeople.com",
            "eightfold.ai",
            "icims.com",
            "workdayjobs.com",
            "careerwebsite.com",
            "jobtarget.com",
        ))
        if not (same or known):
            continue

        if any(re.search(pat, h, re.I) for pat in job_patterns):
            out.add(h.split("#", 1)[0])

    # Embedded/hydrated URLs.
    raw2 = html.unescape(raw or "").replace("\\/", "/")
    for m in re.finditer(r'https?://[^"\'<>\s]+', raw2):
        h = m.group(0).rstrip(".,);")
        hp = urlparse(h)
        host = hp.netloc.lower().replace("www.", "")
        if not host:
            continue
        if (
            host == base_host
            or any(x in host for x in (
                "successfactors.com", "phenompeople.com", "eightfold.ai",
                "icims.com", "workdayjobs.com", "careerwebsite.com",
                "jobtarget.com",
            ))
        ):
            if any(re.search(pat, h, re.I) for pat in job_patterns):
                out.add(h.split("#", 1)[0])

    return out


def _direct_board_job(src, url, raw):
    # Structured JobPosting is the cleanest source.
    j = _job_from_detail(src, url, raw)
    if j:
        return j

    soup = BeautifulSoup(raw, "html.parser")
    txt = clean(soup.get_text(" "))

    pd = _direct_board_date(raw)
    if not pd or pd < CUTOFF:
        return None

    h1 = soup.find("h1")
    title = clean(h1.get_text(" ") if h1 else "")
    if not title:
        for node in soup.find_all(["h2", "h3"]):
            cand = clean(node.get_text(" "))
            if 3 <= len(cand) <= 180:
                title = cand
                break
    if not title:
        return None

    main = (
        soup.find("main")
        or soup.find("article")
        or soup.find(attrs={"class": re.compile(
            r"(job.?description|job.?detail|posting.?description|entry-content)",
            re.I,
        )})
        or soup
    )
    desc = clean(main.get_text(" "))
    if len(desc) < 250:
        return None

    loc = ""
    for pat in (
        r"(?:Job Location|Location)\s*:?\s*"
        r"([A-Za-z0-9 .,'/\-&]+?)(?=\s+(?:Job Type|Employment Type|Category|Department|Posted|Apply|$))",
        r"\b([A-Z][A-Za-z .'-]+,\s*[A-Z]{2})\b",
    ):
        m = re.search(pat, txt)
        if m:
            loc = clean(m.group(1))
            break

    canonical = url.split("#", 1)[0]
    jid = hashlib.sha1(canonical.encode()).hexdigest()[:16]

    return Job(
        jid,
        title,
        src["Company"],
        desc,
        pd,
        jobtype(title, txt),
        category(title, desc, src["Industry"], src["Company"]),
        canonical,
        src["URL"],
        src["URL"],
        "",
        normalize_work_arrangement(desc, loc or txt),
        loc,
        "",
        infer_country(loc or txt, src["Company"], desc),
    )


def batch_direct_board(src):
    """Safe multi-employer direct-board collector for v15.

    It crawls only a bounded set of public listing/detail pages. Any bad page
    is skipped, so one employer cannot reintroduce feed-wide errors.
    """
    starts = [src["URL"]]

    # Known alternate public listing URLs for the five v15 targets.
    company = clean(src.get("Company", "")).lower()
    extras = {
        "rogers sports & media": [
            "https://jobs.rogers.com/go/Rogers-Sports-and-Media/8824500/",
        ],
        "cumulus media": [
            "https://jobs.cumulusmedia.com/jobs",
        ],
        "bmi": [
            "https://careers.bmi.com/jobs/",
        ],
        "associated press (ap)": [
            "https://careers.ap.org/go/View-All-Jobs/4304700/",
        ],
        "christian music broadcasters (cmb)": [
            "https://cmbonline.org/jobs/",
        ],
    }
    starts.extend(extras.get(company, []))
    starts = list(dict.fromkeys(starts))

    queue = list(starts)
    seen_pages = set()
    details = set()

    while queue and len(seen_pages) < 60 and len(details) < 1500:
        page = queue.pop(0)
        if page.rstrip("/") in seen_pages:
            continue
        seen_pages.add(page.rstrip("/"))

        try:
            r = req("GET", page)
        except Exception:
            continue

        final_url = str(getattr(r, "url", "") or page)
        soup = BeautifulSoup(r.text, "html.parser")

        candidates = _direct_board_candidate_links(final_url, r.text)

        for h in candidates:
            # Avoid looping on the listing root itself.
            if h.rstrip("/") == final_url.rstrip("/"):
                continue
            details.add(h)

        # Follow only obvious pagination/list navigation on the same host.
        for a in soup.find_all("a", href=True):
            label = clean(a.get_text(" ")).lower()
            href = urljoin(final_url, a["href"])
            if label in {"next", "next page", "older", "more jobs", "view more"} or re.search(
                r"(?:page|start|offset)=\d+", href, re.I
            ):
                if urlparse(href).netloc.lower() == urlparse(final_url).netloc.lower():
                    if href.rstrip("/") not in seen_pages:
                        queue.append(href)

    out = []
    seen_ids = set()

    for url in sorted(details):
        try:
            rr = req("GET", url)
            final_url = str(getattr(rr, "url", "") or url)
            j = _direct_board_job(src, final_url, rr.text)
            if j and j.id not in seen_ids:
                seen_ids.add(j.id)
                out.append(j)
        except Exception:
            continue

    return out


V16_TARGETS = {
    "cnn",
    "paramount",
    "disney / abc",
    "espn",
    "gray media",
}


def _recent_detail_job(src, url):
    """Fetch one detail page and use the shared strict JobPosting parser."""
    try:
        r = req("GET", url)
        return _job_from_detail(src, str(getattr(r, "url", "") or url), r.text)
    except Exception:
        return None


def _crawl_rendered_job_board(src, starts, allow_hosts=None, max_pages=40, max_jobs=1500):
    """Bounded server-rendered board crawler used by several v16 targets."""
    allow_hosts = {h.lower().replace("www.", "") for h in (allow_hosts or [])}
    queue = list(dict.fromkeys(starts))
    seen_pages = set()
    detail_urls = set()

    while queue and len(seen_pages) < max_pages and len(detail_urls) < max_jobs:
        page = queue.pop(0)
        key = page.rstrip("/")
        if key in seen_pages:
            continue
        seen_pages.add(key)

        try:
            r = req("GET", page)
        except Exception:
            continue

        final_url = str(getattr(r, "url", "") or page)
        soup = BeautifulSoup(r.text, "html.parser")
        final_host = urlparse(final_url).netloc.lower().replace("www.", "")

        for a in soup.find_all("a", href=True):
            h = urljoin(final_url, a["href"])
            hp = urlparse(h)
            host = hp.netloc.lower().replace("www.", "")
            if allow_hosts and host not in allow_hosts:
                continue
            if not allow_hosts and host != final_host:
                continue

            low = hp.path.lower()
            q = hp.query.lower()

            # Likely individual job detail URLs.
            if (
                re.search(r"/job/[^/]+", low)
                or re.search(r"/jobs/\d+", low)
                or "/jobdetails/" in low
                or "/job-detail/" in low
                or ("jobid=" in q and "search" not in low)
            ):
                if h.rstrip("/") != final_url.rstrip("/"):
                    detail_urls.add(h.split("#", 1)[0])
                continue

            # Follow only obvious listing pagination/navigation.
            label = clean(a.get_text(" ")).lower()
            if (
                re.search(r"\b(next|more jobs|view more|older)\b", label)
                or re.search(r"[?&](page|p|start|offset|from)=\d+", h, re.I)
                or re.search(r"/page/\d+", low)
            ):
                if h.rstrip("/") not in seen_pages:
                    queue.append(h)

        # Recover embedded job URLs from application state.
        raw = html.unescape(r.text or "").replace("\\/", "/")
        for m in re.finditer(r'https?://[^"\'<>\s]+', raw):
            h = m.group(0).rstrip(".,);")
            hp = urlparse(h)
            host = hp.netloc.lower().replace("www.", "")
            if allow_hosts and host not in allow_hosts:
                continue
            low = hp.path.lower()
            if (
                re.search(r"/job/[^/]+", low)
                or re.search(r"/jobs/\d+", low)
                or "/jobdetails/" in low
                or "/job-detail/" in low
            ):
                detail_urls.add(h.split("#", 1)[0])

    out = []
    seen_ids = set()
    for url in sorted(detail_urls):
        j = _recent_detail_job(src, url)
        if j and j.id not in seen_ids:
            seen_ids.add(j.id)
            out.append(j)
    return out



def rippling_public_jobs(src):
    """Read active posts and ATS creation dates from Rippling's public pages."""
    board = src["URL"].rstrip("/")
    response = req("GET", board)
    response.raise_for_status()
    soup = BeautifulSoup(response.text, "html.parser")
    urls = set()
    for anchor in soup.select("a[href]"):
        url = urljoin(board, anchor["href"])
        if url.startswith(board + "/") and re.fullmatch(r"[0-9a-f-]{36}", url.rsplit("/", 1)[-1]):
            urls.add(url)
    PUBLIC_BOARD_ENUMERATION[clean(src["Company"]).lower()] = len(urls)
    jobs = []
    for url in sorted(urls):
        response = req("GET", url)
        if response.status_code == 404:
            continue
        response.raise_for_status()
        data = BeautifulSoup(response.text, "html.parser").find("script", id="__NEXT_DATA__")
        if not data:
            continue
        post = json.loads(data.get_text())["props"]["pageProps"].get("apiData", {}).get("jobPost") or {}
        if post.get("url") != url or post.get("unlistedFromSearch") or not post.get("activeJobApplication"):
            continue
        title = clean(post.get("name"))
        posted = pdate(post.get("createdOn"))
        employment = (post.get("employmentType") or {}).get("id") or ""
        role_type = jobtype(title, employment)
        location = next(iter(post.get("workLocations") or []), "")
        if not (
            posted
            and title
            and location
            and (
                clean(src["Company"]).casefold() == "onerpm"
                or job_is_fresh_date(posted, role_type, src["Company"])
            )
        ):
            continue
        description = format_description("".join((post.get("description") or {}).values()))
        if len(strip_html(description)) < 200:
            continue
        jobs.append(Job(
            post["uuid"], title, src["Company"], description, posted, role_type,
            category(title, description, src["Industry"], src["Company"]),
            url, board, board, "", normalize_work_arrangement(description, location, title),
            location, "", infer_country(location),
        ))
    return jobs


def las_vegas_grand_prix_jobs(src):
    """Keep media roles from the Grand Prix's official recruiting partner."""
    board = src["URL"].rstrip("/")
    response = req("GET", board)
    response.raise_for_status()
    soup = BeautifulSoup(response.text, "html.parser")
    urls = {
        urljoin(board, anchor["href"])
        for anchor in soup.select("a[href]")
        if urljoin(board, anchor["href"]).startswith(board + "/")
        and re.search(r"-\d+$", urlparse(anchor["href"]).path)
    }
    PUBLIC_BOARD_ENUMERATION[clean(src["Company"]).lower()] = len(urls)
    jobs = []
    for url in sorted(urls):
        job = _recent_detail_job(src, url)
        if job and job.country in {"US", "CA"} and re.search(
            r"\b(?:broadcast|content|communications|design(?:er)?|marketing|media|production|public relations|video)\b",
            job.title, re.I,
        ) and job_is_fresh(job):
            jobs.append(job)
    return jobs


def rogers_successfactors(src):
    """Read Rogers Sports & Media's public SAP SuccessFactors job board."""
    listing_url = src["URL"]
    response = req("GET", listing_url)
    soup = BeautifulSoup(response.text, "html.parser")
    jobs = []
    seen = set()

    for anchor in soup.find_all("a", href=True):
        detail_url = urljoin(str(getattr(response, "url", "") or listing_url), anchor["href"]).split("#", 1)[0]
        path = urlparse(detail_url).path
        match = re.search(r"/job/[^/]+/(\d+)/?$", path, re.I)
        if not match or detail_url in seen:
            continue
        seen.add(detail_url)
        row = anchor.find_parent("tr")
        listing_text = clean(row.get_text(" ", strip=True)) if row else ""
        posted = None
        for pattern in (
            r"\b([A-Z][a-z]{2,8}\s+\d{1,2},?\s+20\d{2})\b",
            r"\b(20\d{2}-\d{2}-\d{2})\b",
            r"\b(\d{1,2}/\d{1,2}/20\d{2})\b",
        ):
            found = re.search(pattern, listing_text)
            if found:
                posted = pdate(found.group(1))
                if posted:
                    break
        if not posted or posted < CUTOFF:
            continue

        try:
            detail_response = req("GET", detail_url)
        except Exception:
            continue
        detail_soup = BeautifulSoup(detail_response.text, "html.parser")
        page_text = clean(detail_soup.get_text(" ", strip=True))
        heading = detail_soup.find("h1")
        title = clean(heading.get_text(" ", strip=True)) if heading else clean(anchor.get_text(" ", strip=True))
        if not title:
            continue

        description_node = detail_soup.select_one(
            "[itemprop='description'], .jobdescription, .job-description, "
            ".jobDescription, #job-description, main"
        )
        description_text = clean(description_node.get_text(" ", strip=True)) if description_node else page_text
        if len(description_text) < 120:
            description_text = page_text
        if len(description_text) < 120:
            continue
        description = format_description(str(description_node) if description_node else description_text)

        location = ""
        location_match = re.search(
            r"\b([A-Z][A-Za-z .'-]+,\s*(?:[A-Z]{2}|[A-Z][a-z]+),\s*(?:CA|US|USA))\b",
            page_text,
        )
        if location_match:
            location = clean(location_match.group(1))
        if not location and listing_text:
            location_match = re.search(
                r"\b([A-Z][A-Za-z .'-]+,\s*[A-Z]{2},\s*CA)\b",
                listing_text,
            )
            if location_match:
                location = clean(location_match.group(1))
        country = "CA" if re.search(r"\b(?:Canada|CA)\b", location + " " + listing_text) else infer_country(page_text, src["Company"], description)
        if country not in {"US", "CA"}:
            continue

        jobs.append(Job(
            match.group(1),
            title,
            src["Company"],
            description,
            posted,
            jobtype(title, description),
            category(title, description, src.get("Industry", ""), src["Company"]),
            detail_url,
            listing_url,
            listing_url,
            "",
            normalize_work_arrangement(description, location, title),
            location,
            "",
            country,
        ))
    print(f"Rogers SuccessFactors: enumerated={len(seen)} eligible={len(jobs)}")
    return jobs


def cox_successfactors(src):
    """Cox Media Group: SAP SuccessFactors public career site.

    CMG's /viewalljobs/ page is a category landing page. The real server-
    rendered job table lives at /go/All-Jobs/9298500/ and paginates with
    SuccessFactors path offsets such as /25/... . Crawl that surface directly,
    collect canonical /job/.../<requisition-id>/ URLs, then pass each detail
    page through the project's normal recent-job validator.
    """
    base = "https://careers.cmg.com/go/All-Jobs/9298500/"
    queue = [base]
    seen_pages = set()
    detail_urls = []
    seen_detail = set()

    while queue and len(seen_pages) < 12 and len(detail_urls) < 500:
        page = queue.pop(0)
        page_key = page.split("#", 1)[0]
        if page_key in seen_pages:
            continue
        seen_pages.add(page_key)

        try:
            r = req("GET", page)
        except Exception:
            continue

        final_url = str(getattr(r, "url", "") or page)
        soup = BeautifulSoup(r.text, "html.parser")

        for a in soup.find_all("a", href=True):
            h = urljoin(final_url, a["href"]).split("#", 1)[0]
            hp = urlparse(h)
            host = hp.netloc.lower().replace("www.", "")
            if host != "careers.cmg.com":
                continue

            low = hp.path.lower()

            # CMG canonical individual job details look like:
            # /job/Orlando-Media-Consultant.../1403972500/
            if re.search(r"/job/[^/]+/\d+/?$", low):
                if h not in seen_detail:
                    seen_detail.add(h)
                    detail_urls.append(h)
                continue

            # Follow SuccessFactors "All Jobs" pagination regardless of whether
            # the anchor label is a number, chevron, or Next.
            if low.startswith("/go/all-jobs/9298500/"):
                if h.rstrip("/") != base.rstrip("/") and h not in seen_pages:
                    queue.append(h)

        # Defensive recovery of embedded canonical job URLs.
        raw = html.unescape(r.text or "").replace("\\/", "/")
        for m in re.finditer(
            r'https?://careers\.cmg\.com/job/[^"\'<>\s]+?/\d+/?',
            raw,
            re.I,
        ):
            h = m.group(0).rstrip(".,);")
            if h not in seen_detail:
                seen_detail.add(h)
                detail_urls.append(h)

    out = []
    seen_ids = set()

    for url in detail_urls:
        try:
            r = req("GET", url)
        except Exception:
            continue

        final = str(getattr(r, "url", "") or url)
        soup = BeautifulSoup(r.text, "html.parser")
        html_text = r.text or ""

        # Canonical SuccessFactors requisition id is the trailing numeric URL id.
        m_id = re.search(r"/(\d+)/?(?:\?|$)", urlparse(final).path + "?")
        if not m_id:
            m_id = re.search(r"/(\d+)/?$", urlparse(final).path)
        if not m_id:
            continue
        jid = m_id.group(1)

        # Prefer JobPosting JSON-LD title/date/location/description.
        jld = None
        for sc in soup.find_all("script", type="application/ld+json"):
            try:
                obj = json.loads(sc.string or sc.get_text() or "{}")
            except Exception:
                continue
            candidates = obj if isinstance(obj, list) else [obj]
            for cand in candidates:
                if isinstance(cand, dict) and str(cand.get("@type","")).lower() == "jobposting":
                    jld = cand
                    break
            if jld:
                break

        # Cox's JSON-LD/page heading can be polluted by OneTrust and return
        # "Cookie Consent Manager". The visible job body is authoritative:
        # "Job Title: <real title> Position Overview ..."
        visible_title = clean(soup.get_text(" ", strip=True))
        mt = re.search(
            r"\bJob Title:\s*(.+?)\s+Position Overview\b",
            visible_title,
            re.I,
        )
        title = clean(mt.group(1)) if mt else ""

        # Defensive fallback only if Cox changes the body labels.
        if not title:
            jld_title = clean((jld or {}).get("title", ""))
            if jld_title.lower() not in {
                "cookie consent manager",
                "cookie manager",
                "privacy preference center",
            }:
                title = jld_title

        if not title:
            for h in soup.find_all(["h1", "h2"]):
                cand = clean(h.get_text(" ", strip=True))
                if cand and cand.lower() not in {
                    "cookie consent manager",
                    "cookie manager",
                    "privacy preference center",
                    "cox media group careers",
                    "careers",
                }:
                    title = cand
                    break

        if not title:
            continue

        # Cox SuccessFactors exposes current posting dates either in JSON-LD or
        # visible labels such as "Date: Aug 28, 2026".
        pd = None
        raw_date = clean((jld or {}).get("datePosted", ""))
        if raw_date:
            pd = parsedate(raw_date)
        if not pd:
            visible = soup.get_text(" ", strip=True)
            for pat in [
                r"(?:Date Posted|Posted Date|Date)\s*[:\-]\s*"
                r"([A-Z][a-z]{2,8}\s+\d{1,2},\s+\d{4})",
                r"(?:Date Posted|Posted Date|Date)\s*[:\-]\s*"
                r"(\d{1,2}/\d{1,2}/\d{4})",
            ]:
                md = re.search(pat, visible, re.I)
                if md:
                    pd = parsedate(md.group(1))
                    if pd:
                        break
        # Cox does not reliably expose a posting date on its public
        # SuccessFactors detail pages. Per MJR feed rules, an open job with no
        # employer posting date uses the MJR discovery date.
        if not pd:
            pd = datetime.now(
                ZoneInfo("America/New_York")
            ).date()

        if pd < CUTOFF:
            continue

        desc_html = ""
        if jld and jld.get("description"):
            desc_html = str(jld.get("description"))
        if not desc_html:
            node = soup.select_one(
                ".jobdescription, .job-description, [itemprop='description'], "
                ".jobDescription, #job-description"
            )
            if node:
                desc_html = str(node)
        description_text = clean(BeautifulSoup(desc_html, "html.parser").get_text(" ", strip=True))
        if len(description_text) < 80:
            description_text = clean(soup.get_text(" ", strip=True))
        description_html = format_description(desc_html)
        if len(strip_html(description_html)) < 80:
            description_html = format_description(description_text)

        location = get_location_from_jsonld(jld) if isinstance(jld, dict) else ""

        # Cox prominently exposes the public location directly beneath the
        # title, e.g. "Orlando, FL, US, 32801".
        if not location:
            visible = soup.get_text("\n", strip=True)
            mloc_visible = re.search(
                r"(?:^|\n)Location:\s*\n?\s*"
                r"([^,\n]+),\s*([A-Z]{2}),\s*(US|USA)"
                r"(?:,\s*\d{5})?",
                visible,
                re.I,
            )
            if mloc_visible:
                location = (
                    f"{clean(mloc_visible.group(1))}, "
                    f"{mloc_visible.group(2).upper()}, US"
                )

        city, state, country = "", "", "US"
        if location:
            mloc = re.match(
                r"^([^,]+),\s*([A-Z]{2})(?:\s|,|$)",
                location,
                re.I,
            )
            if mloc:
                city = clean(mloc.group(1))
                state = mloc.group(2).upper()
            else:
                city = clean(location)

        live_apply = final.split("?",1)[0]

        # Run classification from the REAL Cox title, never cookie/privacy text.
        cat = category(title, description_text, src["Industry"], src["Company"])

        # Cox employment type must be explicit. The global helper's broad
        # "part" + "time" text search can false-positive on long descriptions.
        tlow = title.lower()
        dlow = description_text.lower()
        if re.search(r"\b(intern|internship)\b", tlow):
            jt = "Internship"
        elif re.search(r"\bpart[\s-]*time\b|\(pt\)", tlow):
            jt = "Part Time"
        elif re.search(r"\b(full[\s-]*time)\b|\(ft\)", tlow):
            jt = "Full Time"
        elif re.search(
            r"\b(this is|this role is|position is|this position is)\s+(?:an?\s+)?part[\s-]*time\b",
            dlow,
        ):
            jt = "Part Time"
        elif re.search(r"\btemporary\b|\btemp position\b", tlow):
            jt = "Temporary"
        elif re.search(r"\bcontract(?:or)?\b", tlow):
            jt = "Contract"
        else:
            jt = "Full Time"

        # Cox-specific MJR category safeguards.
        low = title.lower()
        context = (title + " " + description_text[:2200]).lower()

        # Commercial traffic/continuity/log scheduling = Business Office.
        # Covers both "Traffic Director" and Cox's "Dir, Traffic - TV" naming.
        if (
            re.search(r"\btraffic (coordinator|assistant|director|manager)\b", low)
            or re.search(r"\b(dir|director|manager|coordinator|assistant)[,\s-]+traffic\b", low)
        ) and re.search(
            r"\b(logs?|commercial|spots?|inventory|wide ?orbit|billing|master control|"
            r"sales operations|continuity|advertiser|agency profiles?)\b",
            context,
        ):
            cat = "Business Office"

        # On-air traffic reporter/anchor = platform category; Cox Radio defaults Radio.
        elif re.search(r"\btraffic (reporter|anchor)\b", low):
            cat = "Television" if re.search(r"\b(tv|television|w[a-z]{2,4}-?tv)\b", low) else "Radio"

        # Clear radio talent/programming/board roles.
        elif re.search(
            r"\b(on[- ]air|air talent|board operator|program director|"
            r"director of operations.*radio|branding.*programming)\b",
            low,
        ) and "radio" in context:
            cat = "Radio"

        # Clear TV newsroom/on-camera/production roles.
        elif re.search(
            r"\b(anchor|reporter|meteorologist|news producer|associate news producer|"
            r"investigative producer|multimedia journalist|news writer)\b",
            low,
        ) and re.search(r"\b(tv|television|w[a-z]{2,4}-?tv|telemundo)\b", context):
            cat = "Journalism"

        # Commercial creative-production roles are Television, not Sales.
        elif re.search(r"\bcommercial (editor|producer|writer|videographer)\b", low) and re.search(
            r"\b(tv|television|telemundo|w[a-z]{2,4}-?tv)\b",
            context,
        ):
            cat = "Television"

        # Sales/revenue roles must beat Digital/Business Office.
        elif re.search(
            r"\b(account executive|media consultant|sales development representative|"
            r"business development consultant|general sales manager|digital media director|"
            r"marketing solutions coordinator|client performance manager)\b",
            low,
        ) or re.search(r"\b(drive|driving|generate|growing?) (?:digital )?revenue\b", context):
            cat = "Sales & Marketing"

        wa = normalize_work_arrangement(description_text, location)

        # Explicit negative remote language must override generic remote keywords.
        # Example Cox copy: "This is not a remote position."
        if re.search(
            r"\b(?:not a remote position|not remote|no remote|remote work (?:is )?not "
            r"(?:available|offered|permitted)|must work (?:on[- ]?site|in[- ]person))\b",
            dlow,
        ):
            wa = "On-Site"

        job = Job(
            jid,
            title,
            src["Company"],
            description_html,
            pd,
            jt,
            cat,
            live_apply,
            src["URL"],
            "https://www.coxmediagroup.com/",
            "",
            wa,
            city,
            state,
            country,
            None,
        )

        if jid not in seen_ids:
            seen_ids.add(jid)
            out.append(job)

    return out


def fox_public(src):
    """Efficient FOX Careers collector.

    FOX search pages can expose hundreds of detail links. To stay safely under the
    crawler's per-domain request cap, enumerate search pages first, stop as soon as
    the retained/new-job quota is satisfied, and cap detail requests below the
    global domain ceiling.
    """
    base = "https://www.foxcareers.com"
    search_url = base + "/Search/SearchResults"
    out = []
    seen = set()

    # Leave headroom beneath the global 175-request/domain safeguard for search
    # pages, retries and any other FOX requests made during the same crawl.
    max_detail_requests = 145
    detail_requests = 0

    # FOX results are newest-first. We only need enough detail pages to populate
    # current jobs inside MJR's retention window.
    for page in range(0, 20):
        if detail_requests >= max_detail_requests:
            break

        url = search_url + f"?page={page}&language=en"
        r = req("GET", url)
        soup = BeautifulSoup(r.text, "html.parser")

        links = []
        page_seen = set()
        for a in soup.find_all("a", href=True):
            href = a.get("href", "")
            if "/Search/JobDetail/" not in href:
                continue
            full = urljoin(base, href)
            rid = re.search(r"/JobDetail/(R\d+)", full, re.I)
            key = rid.group(1).upper() if rid else full.lower()
            if key in page_seen or key in seen:
                continue
            page_seen.add(key)
            links.append((key, full))

        if not links:
            break

        page_current = 0
        page_stale = 0

        for key, detail_url in links:
            if detail_requests >= max_detail_requests:
                break
            if key in seen:
                continue
            seen.add(key)

            detail_requests += 1
            dr = req("GET", detail_url)
            ds = BeautifulSoup(dr.text, "html.parser")
            page_text = clean(ds.get_text(" ", strip=True))

            posted_match = re.search(
                r"Job Posting Date:\s*([A-Za-z]+\s+\d{1,2},\s+\d{4})",
                page_text,
                re.I,
            )
            posted = pdate(posted_match.group(1)) if posted_match else None
            if not posted:
                continue

            # Because FOX search results are newest-first, stale jobs tell us when
            # we've crossed MJR's normal retention window.
            if posted < CUTOFF:
                page_stale += 1
                continue

            page_current += 1

            h1 = ds.find("h1")
            title = clean(h1.get_text(" ", strip=True) if h1 else "")
            if not title:
                continue

            rid_match = re.search(r"Job Number:\s*(R\d+)", page_text, re.I)
            rid = rid_match.group(1).upper() if rid_match else key

            brand_match = re.search(
                r"Job Number:\s*R\d+\s+Brand\s+(.+?)\s+Job Type:",
                page_text,
                re.I,
            )
            brand = clean(brand_match.group(1)) if brand_match else clean(src.get("Company", "FOX"))
            brand = re.sub(r"Error:\s*No label for:\s*SubBrand\s*", "", brand, flags=re.I).strip()
            if re.search(r"\bBig Ten Network\b", page_text, re.I):
                brand = "FOX Sports / Big Ten Network"

            loc_match = re.search(
                r"\bLocation\s+(.+?)\s+Job Posting Date:",
                page_text,
                re.I,
            )
            location = clean(loc_match.group(1)) if loc_match else ""
            location = re.sub(r"\s*;\s*", "; ", location).strip(" ;")

            city = ""
            state = ""
            country = "US"
            primary_loc = location.split(";")[0].strip() if location else ""
            if re.search(r"\bCanada\b", location, re.I):
                country = "CA"
            elif re.search(r"\bUnited Kingdom\b|\bLondon\b", location, re.I):
                country = "GB"
            elif re.search(r"\bIndia\b", location, re.I):
                country = "IN"
            elif re.search(r"\bAustralia\b", location, re.I):
                country = "AU"

            if primary_loc:
                parts = [clean(x) for x in primary_loc.split(",") if clean(x)]
                if len(parts) >= 2:
                    city, state = parts[0], parts[1]
                elif "remote" not in primary_loc.lower():
                    city = primary_loc

            desc_parts = []
            heading = None
            for tag in ds.find_all(["h2", "h3"]):
                if "JOB DESCRIPTION" in clean(tag.get_text(" ", strip=True)).upper():
                    heading = tag
                    break
            if heading:
                for sib in heading.find_all_next():
                    if sib is heading:
                        continue
                    txt = clean(sib.get_text(" ", strip=True))
                    if not txt:
                        continue
                    if sib.name in {"h1", "h2", "h3"} and (
                        "BACK TO SEARCH" in txt.upper() or "PRIVACY" in txt.upper()
                    ):
                        break
                    if sib.name in {"p", "ul", "ol", "h3", "h4"}:
                        desc_parts.append(str(sib))
                    if "equal opportunity employer" in txt.lower():
                        break

            description = format_description("".join(desc_parts))
            if len(strip_html(description)) < 150:
                description = format_description(page_text)

            work = normalize_work_arrangement(description, location, title)
            if re.search(r"\bremote\b", page_text, re.I):
                work = normalize_work_arrangement(
                    description + " Remote", location, title, work
                )

            out.append(Job(
                f"fox-{rid}",
                title,
                brand or "FOX",
                description,
                posted,
                jobtype(title, description),
                (
                    "Journalism"
                    if re.search(r"\b(multimedia reporters?|reporter/streaming host|news reporter)\b", title, re.I)
                    else "Television"
                    if re.search(r"\b(news production director|production automation technician)\b", title, re.I)
                    else category(title, description, "Television", brand or "FOX")
                ),
                detail_url,
                src.get("URL", search_url),
                base,
                "",
                work,
                city,
                state,
                country,
            ))

        # Once a FOX results page contains stale postings and no current postings,
        # we've passed the retention window; do not burn requests on older pages.
        if page_current == 0 and page_stale > 0:
            break

        # If most of the page is already stale, the next page will be older.
        if page_stale > page_current and page_stale >= 5:
            break

    print(
        f"FOX public careers: {len(out)} current jobs "
        f"({detail_requests} detail requests)"
    )
    return out


def paramount_successfactors(src):
    """Paramount SAP SuccessFactors collector — v71.

    Paramount's public board lazy-loads results beyond the first 25.  Use one
    lightweight Playwright listing session to reveal the full board, capture
    individual job URLs plus their listing dates, then request detail pages only
    for jobs inside MJR's freshness window.

    Targeted tests remain isolated by the existing MJR_TEST_COMPANIES controls.
    """
    listing = "https://careers.paramount.com/go/All-Current-Job-Opportunities/8710000/"
    diag = []
    discovered = {}
    detail_urls = []

    def d(msg):
        diag.append(str(msg))

    def extract_date(text):
        # SuccessFactors listing uses dates like "Aug 31, 2026".
        for pat in (
            r"\b(?:Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)"
            r"\s+\d{1,2},\s+20\d{2}\b",
            r"\b\d{1,2}/\d{1,2}/20\d{2}\b",
        ):
            m = re.search(pat, text or "", re.I)
            if m:
                return pdate(m.group(0))
        return None

    d("PARAMOUNT SUCCESSFACTORS v71")
    d(f"source={src.get('URL','')}")
    d(f"listing={listing}")

    # First try the fully rendered listing.  Paramount exposes a "More Search
    # Results" control that appends additional rows.
    if sync_playwright is not None:
        try:
            with sync_playwright() as p:
                browser = p.chromium.launch(headless=True)
                page = browser.new_page(
                    user_agent=(
                        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                        "AppleWebKit/537.36 (KHTML, like Gecko) "
                        "Chrome/152.0.0.0 Safari/537.36"
                    )
                )
                page.goto(listing, wait_until="domcontentloaded", timeout=60000)
                try:
                    page.wait_for_load_state("networkidle", timeout=15000)
                except Exception:
                    page.wait_for_timeout(3000)

                last_count = -1
                stable_rounds = 0

                for round_no in range(1, 30):
                    rows = page.evaluate(
                        """() => {
                          const out = [];
                          for (const a of document.querySelectorAll('a[href]')) {
                            const href = a.href || '';
                            if (!/careers\\.paramount\\.com\\/job\\//i.test(href)) continue;
                            let box = a.closest('li, tr, article, .job, .jobResultItem, .searchResultsShell');
                            if (!box) box = a.parentElement;
                            out.push({
                              href,
                              text: (box && box.innerText) ? box.innerText : (a.innerText || '')
                            });
                          }
                          return out;
                        }"""
                    )

                    for row in rows:
                        href = (row.get("href") or "").split("#", 1)[0]
                        if not href:
                            continue
                        pd = extract_date(row.get("text") or "")
                        prev = discovered.get(href)
                        # Keep a discovered listing date when available.
                        if href not in discovered or (not prev and pd):
                            discovered[href] = pd

                    count = len(discovered)
                    d(f"LISTING round={round_no} discovered={count}")

                    if count == last_count:
                        stable_rounds += 1
                    else:
                        stable_rounds = 0
                    last_count = count

                    # Stop if the full board appears loaded and the button is gone,
                    # or if multiple rounds produce no new jobs.
                    more = page.get_by_role("button", name=re.compile(r"More Search Results", re.I))
                    if more.count() == 0:
                        # Some SuccessFactors themes render a link/div instead.
                        more = page.get_by_text(re.compile(r"More Search Results", re.I), exact=False)

                    if more.count() == 0 or stable_rounds >= 2:
                        break

                    clicked = False
                    for i in range(min(more.count(), 3)):
                        try:
                            el = more.nth(i)
                            if el.is_visible():
                                el.click(timeout=8000)
                                clicked = True
                                page.wait_for_timeout(1800)
                                break
                        except Exception:
                            continue
                    if not clicked:
                        break

                browser.close()
        except Exception as e:
            d(f"PLAYWRIGHT_ERROR {type(e).__name__}:{e}")

    # Server-rendered fallback if Playwright failed to expose links.
    if not discovered:
        try:
            r = req("GET", listing)
            soup = BeautifulSoup(r.text, "html.parser")
            for a in soup.find_all("a", href=True):
                href = urljoin(listing, a["href"]).split("#", 1)[0]
                if urlparse(href).netloc.lower().replace("www.", "") != "careers.paramount.com":
                    continue
                if "/job/" not in urlparse(href).path.lower():
                    continue
                box = a.find_parent(["li", "tr", "article", "div"])
                txt = clean(box.get_text(" ")) if box else clean(a.get_text(" "))
                discovered[href] = extract_date(txt)
            d(f"SERVER_FALLBACK discovered={len(discovered)}")
        except Exception as e:
            d(f"SERVER_FALLBACK_ERROR {type(e).__name__}:{e}")

    # Prefer listing-date prefiltering. Unknown-date links remain eligible so a
    # detail page can make the final freshness decision.
    fresh_candidates = []
    dated_old = 0
    for href, pd in discovered.items():
        if pd and pd < CUTOFF:
            dated_old += 1
            continue
        fresh_candidates.append((href, pd))

    # Newest first where the listing supplied a date.
    fresh_candidates.sort(key=lambda x: (x[1] or date.min), reverse=True)
    detail_urls = [u for u, _ in fresh_candidates]

    d(f"DISCOVERED_TOTAL={len(discovered)}")
    d(f"LISTING_OLD_SKIPPED={dated_old}")
    d(f"DETAIL_CANDIDATES={len(detail_urls)}")

    out = []
    seen_ids = set()

    for url, listing_date in fresh_candidates[:300]:
        try:
            r = req("GET", url)
            final = str(getattr(r, "url", "") or url).split("#", 1)[0]
            soup = BeautifulSoup(r.text or "", "html.parser")
            visible = clean(soup.get_text(" ", strip=True))

            # Paramount detail pages expose the real title in H1.
            h1 = soup.find("h1")
            title = clean(h1.get_text(" ", strip=True) if h1 else "")
            if not title:
                d(f"REJECT title_missing {final}")
                continue

            # Req ID is visible on the detail page and is a better stable ID than
            # the large SuccessFactors URL object ID.
            jid = ""
            m_req = re.search(r"\bReq ID:\s*([A-Z0-9_-]{3,})\b", visible, re.I)
            if m_req:
                jid = clean(m_req.group(1))
            if not jid:
                # Paramount also places the requisition number directly under H1.
                h1_parent = h1.parent if h1 else None
                near = clean(h1_parent.get_text(" ", strip=True)) if h1_parent else visible[:1000]
                m_req = re.search(r"\b(\d{4,8})\b", near)
                if m_req:
                    jid = m_req.group(1)
            if not jid:
                m_url = re.search(r"/(\d{6,12})/?$", urlparse(final).path)
                jid = m_url.group(1) if m_url else hashlib.sha1(final.encode()).hexdigest()[:16]
            if jid in seen_ids:
                continue

            # The listing date is authoritative for Paramount. Detail pages do
            # not reliably repeat the posting date in machine-readable form.
            pd = listing_date or TODAY
            if pd < CUTOFF:
                continue

            # Description: prefer the main job body and remove navigation noise.
            main = (
                soup.select_one(".jobdescription, .job-description, [itemprop='description'], "
                                ".jobDescription, #job-description")
                or soup.find("main")
                or soup
            )
            desc = format_description(str(main))
            desc_text = strip_html(desc)
            if len(desc_text) < 200:
                d(f"REJECT description_short {jid} len={len(desc_text)}")
                continue

            # Header metadata is compact and appears before the main description:
            # title / req / location / function / market / job type / work model.
            head = clean(" ".join(
                x.get_text(" ", strip=True)
                for x in soup.find_all(["h1","h2","div","span","p"])[:120]
            ))

            # Location examples:
            # New York, NY, US, 10019
            # Milan, Milan, IT, 20121
            # Budapest, HU
            city = state = ""
            country = "US"
            loc_match = re.search(
                r"\b([A-Za-zÀ-ÿ .'-]+),\s*([A-Za-z]{2,30}),\s*"
                r"(US|USA|CA|GB|UK|IT|RO|HU|DE|FR|ES|NL|PL|AU|NZ|MX|BR|AR|CL)"
                r"(?:,\s*[A-Z0-9 -]{3,10})?\b",
                visible[:1800],
                re.I,
            )
            if loc_match:
                city = clean(loc_match.group(1))
                region = clean(loc_match.group(2))
                cc = loc_match.group(3).upper()
                country = {"USA":"US","UK":"GB"}.get(cc, cc)
                if country in {"US","CA"}:
                    state = region.upper() if len(region) == 2 else region
                else:
                    state = "" if region.lower() == city.lower() else region
            else:
                loc2 = re.search(
                    r"\b([A-Za-zÀ-ÿ .'-]+),\s*(US|USA|CA|GB|UK|IT|RO|HU|DE|FR|ES|NL|PL|AU|NZ|MX|BR|AR|CL)\b",
                    visible[:1800],
                    re.I,
                )
                if loc2:
                    city = clean(loc2.group(1))
                    cc = loc2.group(2).upper()
                    country = {"USA":"US","UK":"GB"}.get(cc, cc)

            # Explicit Paramount job type.
            meta = visible[:2200]
            if re.search(r"\bInternship\b", meta, re.I) or re.search(r"\b(intern|internship)\b", title, re.I):
                jt = "Internship"
            elif re.search(r"\bPart[- ]Time\b", meta, re.I):
                jt = "Part Time"
            elif re.search(r"\bTemporary\b|\bPer Diem\b|\bFreelance\b|\bNon-Staff\b", meta, re.I):
                jt = "Temporary"
            else:
                jt = "Full Time"

            # Paramount work arrangement must come from an explicit job-level
            # statement. Do not classify from generic benefits/event boilerplate
            # that happens to contain words such as "remote" or "virtual".
            wa = "On-Site"

            # First look for compact SuccessFactors header labels.
            header_slice = visible[:2600]
            work_model = ""
            for pat in (
                r"\bWork(?:place|ing)?\s*(?:Model|Arrangement|Location|Type)\s*[:\-]?\s*"
                r"(On[- ]?Site|Onsite|Hybrid|Remote|Office First)\b",
                r"\bJob\s*Type\s*[:\-]?\s*(?:Full[- ]?Time|Part[- ]?Time|Temporary|Internship)"
                r".{0,180}?\b(On[- ]?Site|Onsite|Hybrid|Remote|Office First)\b",
            ):
                mm = re.search(pat, header_slice, re.I | re.S)
                if mm:
                    work_model = clean(mm.group(1))
                    break

            wm = work_model.lower()
            if wm:
                if "hybrid" in wm:
                    wa = "Hybrid"
                elif "remote" in wm:
                    wa = "Remote"
                else:
                    wa = "On-Site"
            else:
                # Fall back to the conservative global v64 classifier. It
                # requires language about THIS position, not incidental mentions.
                wa = normalize_work_arrangement(
                    desc,
                    ", ".join(x for x in [city, state, country] if x),
                )

            cat = category(title, desc, src["Industry"], src["Company"])
            low = title.lower()
            dlow = desc_text.lower()

            if jt == "Internship":
                cat = "Internships"

            # Definitive MJR title-first rules.
            elif re.search(r"\bsales\b", low) and "salesforce" not in low:
                cat = "Sales & Marketing"

            elif re.search(r"\b(business supervisor|business director|director,? business|supervisor,? business)\b", low):
                cat = "Business Office"

            elif re.search(r"\b(master control|master control operator|master control supervisor|master control coordinator)\b", low):
                cat = "Television"

            elif re.search(r"\b(production technician|assignment desk(?: assistant| editor| manager| coordinator)?)\b", low):
                cat = "Television"

            # Engineering / technical roles first.
            elif re.search(
                r"\b(software|data engineer|data scientist|machine learning|ml|devops|cloud|"
                r"network|systems?|security|cyber|technology|technical|engineer|engineering|"
                r"broadcast maintenance|maintenance technician|403\s*\(?g\)?\s*(?:maintenance )?technician|"
                r"media operations specialist)\b",
                low,
            ) and not re.search(r"\b(sales|marketing|account executive)\b", low):
                cat = "Engineering"

            # Sales, advertising, revenue and marketing.
            elif re.search(
                r"\b(account executive|account manager|sales|advertising|ad sales|revenue|"
                r"business development|account management|partnership marketing|"
                r"integrated marketing|performance marketing|retail marketing|"
                r"partnership sales|sponsorship|biddable platforms)\b",
                low,
            ):
                cat = "Sales & Marketing"

            # Product / UX / streaming / social are Digital unless technical
            # engineering rules above already matched.
            elif re.search(
                r"\b(product management|product manager|product designer|ux|ui|"
                r"digital|streaming|social media|social video|merchandising)\b",
                low,
            ):
                cat = "Digital"

            # CBS/local television newsroom and production functions.
            elif re.search(
                r"\b(anchor|meteorologist|weather anchor|news producer|executive producer|"
                r"assignment editor|assignment desk|photojournalist|photographer|newscast|broadcast director|master control|production technician|"
                r"tv producer|television producer|studio technician|broadcast technician|"
                r"news director|producer/editor|multi-skilled producer|line producer|"
                r"multi-skilled journalist|sports reporter|toc/editor)\b",
                low,
            ) or (
                re.search(r"\bcbs news and stations\b|\bcbs television stations\b|\bwjz\b|\bwwj-tv\b", dlow)
                and re.search(r"\b(producer|director|reporter|anchor|news|studio|photojournalist|photographer)\b", low)
            ):
                cat = "Television"

            elif re.search(r"\bproducer\b", low) and not re.search(r"\b(digital|web|social|podcast|streaming)\b", low):
                cat = "Television"

            elif re.search(r"\b(reporter|journalist|editorial|news writer|correspondent|staff writer)\b", low):
                cat = "Journalism"

            # Finance/accounting/administrative and operational analyst roles.
            elif re.search(
                r"\b(rtr|record to report|t&e|tande|travel and expense|"
                r"business analyst|financial analyst|finance analyst|accountant|"
                r"pension|internal audit|auditor|royalty compliance|fp&a|"
                r"office coordinator|operations assistant|executive assistant)\b",
                low,
            ):
                cat = "Business Office"

            # Catch vague analyst titles using functional description context.
            elif re.search(r"\banalyst\b", low):
                if re.search(
                    r"\b(accounting|general ledger|record to report|travel and expense|"
                    r"accounts payable|accounts receivable|finance|financial reporting|"
                    r"audit|pension|payroll|treasury|tax|collections)\b",
                    dlow[:3500],
                ):
                    cat = "Business Office"
                elif re.search(
                    r"\b(data pipeline|sql|python|data engineering|machine learning|"
                    r"data infrastructure|etl|analytics engineering)\b",
                    dlow[:3500],
                ):
                    cat = "Engineering"
                elif re.search(
                    r"\b(marketing analytics|audience analytics|digital analytics|"
                    r"streaming analytics|product analytics)\b",
                    dlow[:3500],
                ):
                    cat = "Digital"

            j = Job(
                jid,
                title,
                src["Company"],
                desc,
                pd,
                jt,
                cat,
                final,
                src["URL"],
                "https://www.paramount.com/",
                "",
                wa,
                city,
                state,
                country,
            )

            seen_ids.add(j.id)
            out.append(j)

            if len(out) <= 100:
                d(
                    f"ACCEPT {j.id} title={j.title} type={j.jobtype} "
                    f"cat={j.category} loc={j.city},{j.state},{j.country} "
                    f"wa={j.work_arrangement} date={j.date}"
                )
        except Exception as e:
            d(f"DETAIL_ERROR {url} {type(e).__name__}:{e}")

    d(f"FINAL={len(out)}")
    Path("mjr-paramount-diagnostic-v72.txt").write_text(
        "\n".join(diag) + "\n", encoding="utf-8"
    )
    return out


def company_scope_rejection_reason(job_or_dict):
    """Return a reason when a conglomerate job is outside MJR's media scope."""
    get = (
        (lambda key, default="": getattr(job_or_dict, key, default))
        if isinstance(job_or_dict, Job)
        else (lambda key, default="": job_or_dict.get(key, default))
    )
    company = clean(get("company", "")).lower()
    title = clean(get("title", "")).lower()
    if company == "postmedia" and re.search(r"\b(?:merchandiser|package handler)\b", title):
        return "Postmedia retail or physical distribution job outside media scope"
    description = strip_html(get("description", "")).lower()[:7000]
    if company in {
        "amazon mgm studios", "sony pictures entertainment", "lionsgate studios",
        "netflix", "warner bros.", "the walt disney studios",
    } and (
        re.search(
            r"\b(?:hvac|warehouse (?:associate|operations)|consumer products? - hardlines|"
            r"(?:facilities|building) maintenance|operations optimization - experiences)\b",
            title,
        )
        or title in {"pilot", "customer service lead"}
    ):
        return "Studio facilities, retail or guest operations role outside media scope"
    # High-confidence non-media functions, not words such as "sales",
    # "production", "engineering" or "HR" on their own.
    if re.search(
        r"\b(?:youth soccer coach|ride operator|attractions? operator|"
        r"restaurant server|banquet server|bartender|dishwasher|housekeeper|"
        r"forklift operator|construction superintendent|construction estimator|"
        r"real estate portfolio manager)\b", title,
    ) and not re.search(r"\b(?:on[- ]air|broadcast|news|television|radio)\b", title):
        return "Clearly non-media hospitality, recreation, construction or retail role"

    # Live entertainment companies also advertise unrelated venue/customer
    # operations. Keep concert/media production, booking and marketing.
    venue_company = (
        company in {"aeg", "aeg worldwide", "live nation entertainment", "live nation", "ticketmaster"}
        or company.startswith(("aeg ", "live nation ", "ticketmaster "))
    )
    if venue_company:
        if re.search(
            r"\b(?:box office|ticket (?:sales|agent|seller|taker|representative)|"
            r"ticketing (?:sales|agent|representative|associate|specialist|coordinator|supervisor)|"
            r"guest services?|guest experience|customer care|customer service representative|"
            r"call cent(?:er|re)|contact cent(?:er|re)|"
            r"venue maintenance|building maintenance|private events? (?:sales|rental)|"
            r"event rentals?|parking attendant|usher|concessions)\b",
            title,
        ):
            return "Venue ticketing, guest/customer service or non-media facilities/rental role"
        if re.search(r"\bworkforce (?:planning|management|analyst|scheduler)\b", title) and re.search(
            r"\b(?:call cent(?:er|re)|contact cent(?:er|re)|customer care|customer support|ticketing operations)\b",
            description[:2200],
        ):
            return "Venue/ticketing contact-center workforce role outside media scope"

    location = clean(" ".join(
        str(get(field, "") or "") for field in ("city", "state")
    )).lower()
    text = f" {title} {description} "
    disney_source = _is_disney_url(get("url", "")) or company in {"disney / abc", "espn"}

    # Theme-park businesses share recruiting portals with broadcasters.
    # Use the title and role opening, not conglomerate boilerplate at the end.
    # Generic "production", "studio", "audio" or "video" cannot rescue a ride,
    # stage show or park-operations job.
    park_pattern = (
        r"\b(theme parks?|amusement parks?|water parks?|disney experiences|"
        r"walt disney world|disneyland|disney california adventure|"
        r"disney cruise line|disney vacation club|walt disney imagineering|"
        r"universal (?:orlando|studios hollywood|studios japan|studios singapore|"
        r"epic universe|destinations|creative)|universal islands of adventure|"
        r"universal studios (?:theme )?parks?|universal resorts?|"
        r"parks (?:and|&) resorts|parks, resorts)\b"
    )
    role_opening = re.split(
        r"\b(?:our (?:company|businesses|portfolio)|about (?:us|the company|nbcuniversal|disney))\b",
        description[:2200], maxsplit=1,
    )[0]
    park_in_title = re.search(park_pattern, title)
    park_in_role = re.search(park_pattern, role_opening)
    broadcast_title = re.search(
        r"\b(broadcast(?:ing)?|newscast|newsroom|journalis\w*|"
        r"television|radio|on[- ]air|news (?:anchor|reporter|producer)|"
        r"master control|transmission|streaming)\b",
        title,
    )
    broadcast_duties = re.search(
        r"\b(broadcast (?:engineer\w*|operations|production|systems|"
        r"technolog\w*|network|studio|facilit\w*)|"
        r"(?:produce|producing|direct|directing|support|supporting|maintain|"
        r"maintaining|operate|operating)\b.{0,70}\b"
        r"(?:broadcasts?|newscasts?|newsroom|television|radio station)|"
        r"live (?:television|radio|broadcast)|"
        r"(?:television|radio) (?:production|programming|station|network))\b",
        role_opening,
    )
    if (park_in_title or park_in_role) and not (broadcast_title or broadcast_duties):
        return "Theme-park/resort role without broadcasting duties outside media scope"

    if company == "sony music entertainment" and infer_country(location) not in {"US", "CA"}:
        return "Sony Music job outside the United States and Canada"

    # Empty talent pools are not active vacancies. Keep this title match exact
    # so jobs such as Talent Community Manager remain eligible.
    if re.fullmatch(
        r"(?:join\s+)?(?:our\s+)?(?:the\s+)?talent community!?|"
        r"future opportunities!?|join our talent network!?",
        title,
    ):
        return "Generic talent-community posting, not a specific vacancy"

    if re.search(r"\b(?:real estate|estate) portfolio manager\b", title):
        return "Corporate real-estate portfolio management role outside media scope"

    if disney_source:
        # MJR carries U.S. and Canadian jobs only. Disney's keyword search can
        # silently mix in international openings even when the source is the
        # ESPN or ABC surface.
        foreign_location = re.search(
            r"\b(united kingdom|england|scotland|wales|ireland|france|germany|"
            r"spain|italy|portugal|belgium|switzerland|austria|netherlands|"
            r"sweden|norway|denmark|finland|poland|czechia|romania|greece|"
            r"israel|india|china|japan|singapore|australia|new zealand|"
            r"south africa|argentina|brazil|chile|colombia|mexico|"
            r"hong kong|taiwan|philippines|indonesia|malaysia|thailand|"
            r"united arab emirates|saudi arabia|qatar)\b|"
            r"(?:^|[, /-])(?:hk|gb|uk|fr|de|es|it|pt|be|ch|at|nl|se|no|dk|"
            r"fi|pl|cz|ro|gr|il|in|cn|jp|sg|au|nz|za|ar|br|cl|co|mx|tw|ph|"
            r"id|my|th|ae|sa|qa)(?:$|[, /-])",
            location,
        )
        country = clean(get("country", "")).upper()
        if foreign_location or (country and country not in {"US", "USA", "UNITED STATES", "CA", "CAN", "CANADA"}):
            return "Disney/ESPN job outside the United States and Canada"

        # Disney/ESPN search surfaces can also return international recruiting
        # event postings with no structured city/state. In that case the
        # foreign place appears only in the title/description, so reject clear
        # recruiting-event notices before they can enter the MJR feed.
        foreign_recruiting_event = (
            re.search(
                r"\\b(recruit(?:ing|ment)|hiring|selezione del personale|career(?:s)? event|job fair|open day)\\b",
                text,
            )
            and re.search(
                r"\\b(rome|roma|bari|milan|milano|paris|london|madrid|barcelona|"
                r"berlin|munich|amsterdam|dublin|lisbon|vienna|zurich|geneva|"
                r"france|germany|spain|italy|portugal|ireland|united kingdom)\\b",
                text,
            )
        )
        if foreign_recruiting_event:
            return "Disney/ESPN international recruiting event outside media scope"

        # Clear hospitality, parks, cruise, retail and physical-trade titles.
        # These occasionally leak into Disney's ABC/ESPN search surfaces.
        hard_nonmedia_title = re.search(
            r"\b(chef(?: de partie| de rang)?|demi chef|cook|culinary|"
            r"food\s*(?:&|and)\s*beverage|food service|restaurant server|"
            r"banquet server|cocktail server|bartender|busser|dishwasher|"
            r"housekeep(?:er|ing)|custodial|custodian|lifeguard|"
            r"supply and distribution worker|warehouse worker|"
            r"hotel utility|hotel operations|front desk|bellperson|concierge|"
            r"spa attendant|massage therapist|cosmetologist|"
            r"ride operator|attractions? operator|parking attendant|"
            r"cast member|senior cast member|assistant store manager|store manager|"
            r"merchandise|retail associate|product designer.*apparel|apparel designer|"
            r"entertainment technician|garment technician|parade float driver|"
            r"quality assurance inspector.*mechanical|senior artist.*figure|"
            r"server assistant|claims examiner|"
            r"horticulturist|gardener|"
            r"plumber|carpenter|electrician|hvac|maintenance mechanic|"
            r"construction manager|construction superintendent|construction estimator|"
            r"sculptor|figure finisher|mold maker|scenic painter|artisan|"
            r"animal keeper|ecommerce specialist\s*-\s*video chat)\b",
            title,
        )
        if hard_nonmedia_title:
            return "Disney parks/resort/cruise or hospitality title outside media scope"

        nonmedia_operation_context = re.search(
            r"\b(walt disney world|disneyland resort|disney cruise line|"
            r"disney vacation club|theme park|parks and resorts|parks, resorts|"
            r"resort hotel|guest vacation|disney live entertainment|"
            r"walt disney imagineering|corporate real estate|building systems|"
            r"grounds and hardscapes|facilities maintenance|food and beverage)\b",
            description,
        )
        nonmedia_function_title = re.search(
            r"\b(manager,? operations|operations manager|infrastructure services|"
            r"facilities|building maintenance|maintenance manager|"
            r"creative & advanced development|creative and advanced development|"
            r"guest services|vacation planner|resort|cruise|"
            r"sculpt|statue|figure finishing|mold making|fabrication)\b",
            title,
        )
        if nonmedia_operation_context and nonmedia_function_title:
            return "Disney non-media operations role outside ABC/ESPN scope"

    # Employer-specific non-media exclusions. These are intentionally narrow:
    # MJR still keeps legitimate media support functions such as engineering,
    # software/IT, sales, accounting, legal, HR and newsroom administration.
    if disney_source:
        newly_confirmed_disney_nonmedia = re.search(
            r"\b(recreation host(?:ess)?|pbx (?:phone )?operator|catering server|"
            r"costuming project analyst(?: intern)?|costuming.*(?:analyst|intern)|"
            r"guest services?|vacation planner|resort operations?|"
            r"food service|catering|hospitality)\b",
            title,
        )
        disney_experiences_tech = (
            re.search(r"\bdisney experiences\b", text)
            and re.search(
                r"\b(senior )?technical project manager|technology project manager|"
                r"technical program manager\b",
                title,
            )
            and not re.search(
                r"\b(abc|espn|broadcast|newsroom|news|radio|television|tv|"
                r"streaming|digital media|production|studio|ad tech|advertising)\b",
                text,
            )
        )
        if newly_confirmed_disney_nonmedia or disney_experiences_tech:
            return "Disney/ESPN non-media parks, hospitality, costuming or Experiences role"

        # Disney search surfaces can also bleed theme-park education and
        # vacation/contact-center jobs into ESPN/ABC results. Keep this narrow
        # so genuine ESPN/ABC internships, sales and technology roles survive.
        disney_guest_experience_role = (
            re.search(
                r"\b(conservation education presenter|wilderness explorer|"
                r"vacation planning|consumer direct.*specialist|"
                r"guest service.*specialist|contact center.*specialist)\b",
                text,
            )
            and re.search(
                r"\b(disney'?s animal kingdom|walt disney world|disney central|"
                r"vacation planning|guest service|guests?|theme park)\b",
                text,
            )
            and not re.search(
                r"\b(abc|espn|broadcast|newsroom|journalis|radio|television|tv|"
                r"streaming|digital media|production|studio|sports media)\b",
                text,
            )
        )
        if disney_guest_experience_role:
            return "Disney theme-park education or vacation/contact-center role outside media scope"

    if company in {"fox", "fox corporation", "fox television stations"}:
        fox_nonmedia_title = re.search(
            r"\b(catering|hospitality|mailroom|mail room|receiving|"
            r"facilities (?:assistant|coordinator|manager|specialist|technician)|"
            r"building maintenance|custodial|custodian|food service)\b",
            title,
        )
        if fox_nonmedia_title:
            return "FOX hospitality, receiving, mailroom or facilities role outside media scope"

    if company in {"qvc", "qurate retail group", "qvc group"}:
        # QVC/Qurate operates large fulfillment, distribution and retail
        # businesses alongside its television/eCommerce operation. Exclude
        # physical logistics/store roles while retaining software, IT, digital
        # commerce, marketing, finance and genuine media/broadcast positions.
        qvc_hard_nonmedia_title = re.search(
            r"\b(transportation coordinator|fleet coordinator|dispatch coordinator|"
            r"equipment operator|warehouse|warehouse hiring event|"
            r"fulfillment|distribution center|distribution centre|"
            r"picker|packer|pick[ /-]?pack|material handler|forklift|"
            r"inventory (?:control|specialist|associate|coordinator)|"
            r"receiving|receiver|shipping|yard driver|yard jockey|"
            r"retail associate|store associate|store manager|retail store|"
            r"wave planning|facilities|building maintenance|maintenance tech(?:nician)?|"
            r"maintenance mechanic)\b",
            title,
        )
        qvc_physical_ops_context = re.search(
            r"\b(fulfillment center|fulfillment centre|distribution center|"
            r"distribution centre|warehouse|pick(?:ing)? and pack(?:ing)?|"
            r"pick/pack|shipping and receiving|shipping & receiving|"
            r"inventory control|material handling|forklift|conveyor|"
            r"yard operations|retail store|store operations)\b",
            text,
        )
        qvc_ops_title = re.search(
            r"\b(maintenance|technician|equipment operator|inventory|"
            r"operations associate|operations coordinator|receiver|"
            r"shipping|yard driver|material handler)\b",
            title,
        )
        # Physical-product merchandising/sourcing is outside MJR's scope, but
        # don't catch digital/eCommerce/marketing roles merely because their
        # descriptions mention merchandise.
        qvc_product_merch_title = re.search(
            r"\b(merchandis(?:e|er|ing)|buyer|assistant buyer|"
            r"product sourcing|sourcing (?:specialist|manager|coordinator)|"
            r"category buyer)\b",
            title,
        )
        qvc_media_or_digital_signal = re.search(
            r"\b(broadcast|television|tv|studio|video|audio|production|"
            r"digital|ecommerce|e-commerce|software|engineer|engineering|"
            r"information technology|\bit\b|automation|artificial intelligence|"
            r"machine learning|marketing|advertising|finance|financial|"
            r"accounting|legal|human resources|\bhr\b)\b",
            title,
        )
        if qvc_hard_nonmedia_title:
            return "QVC warehouse, fulfillment, distribution, retail or facilities role outside media scope"
        if qvc_physical_ops_context and qvc_ops_title and not qvc_media_or_digital_signal:
            return "QVC fulfillment/distribution operations role outside media scope"
        if qvc_product_merch_title and not qvc_media_or_digital_signal:
            return "QVC physical-product merchandising or sourcing role outside media scope"

    # Hallmark's store-merchandising and factory jobs do not serve the media
    # audience. Keep corporate finance, HR, creative, marketing, legal and IT.
    if company == "hallmark":
        hallmark_nonmedia_title = re.search(
            r"\b(merchandiser|manufacturing associate|manufacturing planner|"
            r"production operator|machine operator|factory worker|plant operator)\b",
            title,
        )
        if hallmark_nonmedia_title:
            return "Hallmark retail merchandising or manufacturing role outside media scope"

    # Newspaper retail-distribution merchandisers are not newsroom or media
    # business-office roles; other McClatchy vacancies remain eligible.
    if company == "mcclatchy" and re.search(r"\bmerchandiser\b", title):
        return "McClatchy retail merchandising role outside media scope"

    # Keep Live Nation booking, marketing, venue management and event operations.
    # Exclude only front-of-house ticketing, hospitality, culinary and event-crew jobs.
    if company in {"live nation entertainment", "live nation"}:
        live_nation_venue_service = re.search(
            r"\b(box office ticket agent|guest services? (?:manager|supervisor)|"
            r"(?:executive )?sous chef|chef|event (?:set[ -]?up|setup|tear[ -]?down|crew)|"
            r"event set[ -]?up/tear[ -]?down crew)\b",
            title,
        )
        if live_nation_venue_service:
            return "Live Nation venue guest services, culinary or event-crew role outside media scope"

    # Medical-director roles at this healthcare communications agency are
    # clinical subject-matter positions rather than media/communications jobs.
    if company == "real chemistry" and re.search(
        r"\b(associate medical director|medical director|clinical director)\b",
        title,
    ):
        return "Real Chemistry clinical/medical-director role outside media scope"

    # Disney search results include theme-park maintenance, fabrication and
    # guest-arrival jobs. Require park/Experiences context and protect broadcast,
    # newsroom, studio and production roles.
    if disney_source:
        disney_operations_context = re.search(
            r"\b(disney experiences|walt disney world|disneyland|disney store|theme park|"
            r"parks and resorts|central shops|disney cruise line)\b",
            text,
        )
        disney_operations_title = re.search(
            r"\b(guest arrival coordinator|arrival coordinator|store sales associate|"
            r"retail sales associate|sales associate|maintenance engineer|"
            r"cnc specialist|manufacturing planner|planner.{0,20}manufacturing|"
            r"manufacturing.{0,20}planner)\b",
            title,
        )
        disney_media_role = re.search(
            r"\b(abc|espn|broadcast|newsroom|journalis|radio|television|tv|"
            r"streaming|digital media|production|studio|sports media)\b",
            text,
        )
        if disney_operations_context and disney_operations_title and not disney_media_role:
            return "Disney theme-park guest operations, maintenance or manufacturing role outside media scope"

    if company == "paramount":
        paramount_nonmedia_title = re.search(
            r"\b(toy|toys|consumer products?|product design(?:er)?|"
            r"industrial design(?:er)?|packaging design(?:er)?|merchandise design(?:er)?)\b",
            title,
        )
        media_product_signal = re.search(
            r"\b(streaming|paramount\+|pluto|cbs|broadcast|television|tv|"
            r"news|digital media|video|audio|advertising|ad tech|production)\b",
            text,
        )
        if paramount_nonmedia_title and not media_product_signal:
            return "Paramount toys or unrelated consumer-product role outside media scope"

    if company in {"dow jones", "wall street journal / dow jones", "wall street journal", "wsj / dow jones"}:
        dow_jones_nonmedia_title = re.search(
            r"\b(mailroom|mail room|mailroom manager|shipping and receiving|"
            r"shipping & receiving|receiving clerk|facilities|custodial|custodian|"
            r"building maintenance)\b",
            title,
        )
        if dow_jones_nonmedia_title:
            return "Dow Jones mailroom, receiving or facilities role outside media scope"


    # QVC / HSN final scope guard.
    # These employers mix television/eCommerce/media jobs with a large retail,
    # fulfillment, warehouse and physical-product merchandising workforce.
    if company in {"qvc", "hsn", "qurate retail group"}:
        # Explicit fulfillment titles must never be rescued by media-category protection.
        if re.search(
            r"\b(equipment operators?|forklift operators?|warehouse equipment operators?)\b",
            title,
        ):
            return "QVC/HSN equipment/fulfillment role outside media scope"

        qvc_nonmedia_title = re.search(
            r"\b("
            r"equipment operator|forklift|picker|packer|pick pack|warehouse|"
            r"distribution center|fulfillment center|fulfillment associate|"
            r"inventory (?:associate|specialist|control)|shipping|receiving|"
            r"yard driver|material handler|retail team member|retail associate|"
            r"sales associate|seasonal sales|design associate|store associate|"
            r"store manager|assistant store manager|hiring event|"
            r"customer service specialist|customer service representative|"
            r"contact center|call center|order specialist|aging order specialist|"
            r"global sourcing|sourcing specialist|buyer|assistant buyer|"
            r"merchant|merchandiser|merchandising|"
            r"maintenance tech|maintenance technician"
            r")\b",
            title,
        )
        qvc_nonmedia_context = re.search(
            r"\b("
            r"warehouse|distribution center|fulfillment center|pick(?:ing)? and pack|"
            r"shipping and receiving|inventory control|retail store|store location|"
            r"customer service center|contact center|call center|"
            r"physical product|product sourcing|vendor sourcing|"
            r"furniture|kitchen and culinary|apparel merchandise|"
            r"fulfillment operations|distribution operations"
            r")\b",
            description,
        )
        qvc_media_title = re.search(
            r"\b("
            r"broadcast|television|tv |studio|production|producer|video|audio|"
            r"on-air|host|content|social media|digital|ecommerce|e-commerce|"
            r"live commerce|tiktok|marketing|advertising|audience|"
            r"software|engineer|engineering|developer|data|analytics|ai|"
            r"automation|information technology|it operations|cyber|security|"
            r"finance|financial|accounting|legal|human resources|hr "
            r")\b",
            title,
        )
        if qvc_nonmedia_title and not qvc_media_title:
            return "QVC/HSN retail, fulfillment, customer-service or physical-product role outside media scope"
        if qvc_nonmedia_context and qvc_nonmedia_title and not qvc_media_title:
            return "QVC/HSN non-media operations role outside media scope"


    # Paramount final scope guard.
    # Paramount's careers feed includes a substantial consumer-products/licensing
    # business. Keep media, streaming, advertising, technology and normal corporate
    # functions, but exclude physical-product/toy/licensing-design/retail roles.
    if company in {"paramount", "paramount global", "paramount pictures", "paramount skydance"}:
        paramount_nonmedia_title = re.search(
            r"\b("
            r"consumer products?|global toys?|toy designer|toys?|hardlines|softlines|"
            r"licensing design|licensing designer|product licensing|"
            r"retail marketing|retail sr manager|retail senior manager|"
            r"commercial growth and retail|"
            r"cpg and promotions|consumer packaged goods|"
            r"publishing designer|designer, publishing|"
            r"pd designer|product development designer|"
            r"toy & illustration|toy and illustration|"
            r"creative studio - consumer products"
            r")\b",
            title,
        )

        # These are strong media/technology/corporate signals. They protect legitimate
        # Paramount work where words such as "product" or "design" are used for
        # streaming/digital/software rather than physical merchandise.
        paramount_media_title = re.search(
            r"\b("
            r"broadcast|television|film|streaming|paramount\+|pluto|cbs|showtime|"
            r"news|sports|studio|production|producer|editorial|video|audio|content|"
            r"digital|social|audience|advertising|ad sales|sales|marketing|publicity|"
            r"communications|software|engineer|engineering|developer|technology|"
            r"data|analytics|ai|automation|cyber|security|product manager|"
            r"finance|financial|accounting|legal|human resources|hr|business affairs"
            r")\b",
            title,
        )

        # Some physical-product roles include generic marketing/design language, so
        # explicit consumer-products/toy/retail signals take precedence.
        paramount_hard_reject = re.search(
            r"\b("
            r"consumer products?|global toys?|toy designer|hardlines|softlines|"
            r"licensing design|toy & illustration|toy and illustration|"
            r"creative studio - consumer products|commercial growth and retail|"
            r"cpg and promotions|retail marketing"
            r")\b",
            title,
        )

        if paramount_hard_reject:
            return "Paramount consumer-products, toys, licensing-design or retail role outside media scope"
        if paramount_nonmedia_title and not paramount_media_title:
            return "Paramount physical-product/licensing role outside media scope"


    # FOX final scope cleanup.
    # FOX Careers occasionally includes facilities/construction and hospitality
    # positions that are outside MJR's media-job scope.
    # Match every FOX-derived brand emitted by the FOX collector, including
    # FOX Sports / Big Ten Network and other FOX sub-brands.
    if (
        company == "fox"
        or company.startswith("fox ")
        or company.startswith("fox/")
        or company.startswith("fox -")
    ):
        if re.search(
            r"\b(plant operations|facilities|facility operations|construction)\b",
            title,
        ):
            return "FOX facilities/construction role outside media scope"
        if re.search(
            r"\b(members suite specialist|suite host|hospitality host)\b",
            title,
        ):
            return "FOX hospitality role outside media scope"
        if re.search(
            r"\b(chef|catering|culinary|food service|restaurant server|banquet server|bartender)\b",
            title,
        ):
            return "FOX catering, culinary or food-service role outside media scope"


    # Sinclair final scope cleanup.
    # Building/facilities maintenance is outside MJR scope here; this must override
    # the normal Engineering treatment for technical broadcast maintenance.
    if company == "sinclair" or company.startswith("sinclair "):
        if re.search(
            r"\b(facilities maintenance|facility maintenance|building maintenance)\b",
            title,
        ):
            return "Sinclair facilities/building maintenance role outside media scope"

    if company == "meruelo media":
        construction_title = re.search(
            r"\b(construction (?:project )?manager|construction manager|"
            r"construction superintendent|superintendent|estimator|"
            r"project engineer|field engineer|site manager|jobsite manager|"
            r"general contractor|foreman|carpenter|concrete|drywall|"
            r"electrician|plumber|hvac|heavy equipment|construction laborer|"
            r"safety manager|preconstruction|land development|paving|asphalt|"
            r"roadway construction|road construction|construction coordinator)\b",
            title,
        )
        construction_context = re.search(
            r"\b(construction company|construction project|general contractor|"
            r"commercial construction|residential construction|jobsite|job site|"
            r"preconstruction|real estate development|land development|"
            r"concrete|drywall|building contractor|paving|asphalt|"
            r"street reconstruction|roadway construction|road construction|"
            r"utility restoration|utility construction|public works projects?|"
            r"traffic control plans?|temporary parking restrictions|"
            r"no parking.{0,40}(?:restrictions|signs)|meruelo builders|"
            r"meruelo enterprises)\b",
            description,
        )
        generic_project_title = re.search(
            r"\b(project manager|project coordinator|project engineer|"
            r"operations manager|estimator|superintendent|field engineer|"
            r"safety manager|accounting manager|field coordinator|"
            r"coordinator|project administrator|project assistant)\b",
            title,
        )
        if construction_title or (construction_context and generic_project_title):
            return "Meruelo construction-business role outside media scope"

    return ""


def apply_company_scope_filters(jobs):
    kept = []
    rejected = []
    for job in jobs:
        _normalize_disney_metadata(job)
        reason = company_scope_rejection_reason(job)
        if reason:
            rejected.append((job, reason))
        else:
            kept.append(job)
    return kept, rejected


def disney_public(src):
    """Disney/ABC/ESPN public search collector.

    Disney's public search results expose titles, posting dates and canonical
    detail links server-side. Use the employer-specific search URL already
    configured and follow its job links/pagination.
    """
    company = clean(src.get("Company", "")).lower()
    starts = [src["URL"]]
    if company == "disney / abc":
        starts += [
            "https://www.disneycareers.com/en/search-jobs/ABC/391/1",
            "https://jobs.disneycareers.com/search-jobs?k=ABC",
        ]
    elif company == "espn":
        starts += [
            "https://jobs.disneycareers.com/espn",
            "https://jobs.disneycareers.com/search-jobs?ascf=%5B%7B%22key%22%3A%22custom_fields.IndustryCustomField%22%2C%22value%22%3A%22ESPN%22%7D%5D&orgIds=391-28648",
        ]

    return _crawl_rendered_job_board(
        src,
        starts,
        allow_hosts={"disneycareers.com", "jobs.disneycareers.com", "www.disneycareers.com"},
        max_pages=80,
        max_jobs=3000,
    )


def bell_phenom(src):
    """Collect current Bell Media openings from Bell's public Phenom widget."""
    host = "https://jobs.bell.ca"
    body = {
        "lang": "en_ca",
        "deviceType": "desktop",
        "country": "ca",
        "pageName": "search-results",
        "ddoKey": "refineSearch",
        "sortBy": "Most relevant",
        "subsearch": "",
        "from": 0,
        "jobs": True,
        "all_fields": ["category", "location", "brand"],
        "size": 100,
    }
    out = []
    try:
        r = req(
            "POST",
            host + "/widgets",
            json=body,
            headers={"Content-Type": "application/json", "Accept": "application/json"},
        )
        r.raise_for_status()
        payload = r.json()
        jobs = ((payload.get("refineSearch") or {}).get("data") or {}).get("jobs") or []
        for item in jobs:
            if "Media" not in (item.get("multi_category") or []):
                continue
            title = clean(item.get("title"))
            job_id = clean(item.get("jobId") or item.get("reqId"))
            if not title or not job_id:
                continue
            posted = item.get("postedDate") or item.get("dateCreated")
            try:
                posted_date = dtparser.parse(str(posted)).date()
            except Exception:
                continue
            if (TODAY - posted_date).days >= retention_days(jobtype(title)):
                continue
            location = clean(", ".join(item.get("multi_location") or []))
            city, state, country = location, "", "US"
            if re.search(r"washington,?\s*d\.?c\.?", location, re.I):
                city, state, country = "Washington, D.C.", "DC", "US"
            elif location:
                country = clean(item.get("country") or "US")
                state = clean(item.get("state") or "")
            slug = re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")
            url = f"{host}/ca/en/job/BECACA{job_id}EXTERNALENCA/{slug}"
            description = item.get("description") or item.get("descriptionTeaser") or ""
            jt = jobtype(title, description)
            out.append(Job(
                id=f"bell-{job_id}",
                title=title,
                company=src["Company"],
                description=format_description(description),
                date=posted_date,
                jobtype=jt,
                category=category(title, description, src.get("Industry", ""), src["Company"]),
                url=url,
                source=src["URL"],
                company_website=src["URL"],
                logo="",
                city=city,
                state=state,
                country=country,
            ))
    except Exception as e:
        print(f"Bell Media Phenom error: {type(e).__name__}: {e}")
    return out

def wbd_phenom(src):
    """Warner Bros. Discovery / CNN Phenom People collector.

    Try Phenom's public widgets search endpoint first, then fall back to the
    server-rendered CNN search pages. All failures remain source-local.
    """
    host = "https://careers.wbd.com"
    out = []
    seen = set()

    # Public Phenom Career Connect widgets endpoint. Different tenants/releases
    # accept slightly different bodies, so try a small set of safe variants.
    bodies = [
        {
            "lang": "en_us",
            "deviceType": "desktop",
            "country": "us",
            "pageName": "search-results",
            "ddoKey": "refineSearch",
            "sortBy": "Most relevant",
            "subsearch": "",
            "from": 0,
            "jobs": True,
            "all_fields": ["category", "location", "brand"],
            "size": 100,
        },
        {
            "lang": "en_us",
            "deviceType": "desktop",
            "country": "us",
            "pageName": "search-results",
            "ddoKey": "search",
            "from": 0,
            "size": 100,
        },
    ]

    for body in bodies:
        try:
            r = req(
                "POST",
                host + "/widgets",
                json=body,
                headers={
                    "Content-Type": "application/json",
                    "Accept": "application/json",
                },
            )
            payload = r.json()
        except Exception:
            continue

        # Recover any job URLs from the returned JSON regardless of wrapper.
        raw = json.dumps(payload, ensure_ascii=False)
        urls = set()
        for m in re.finditer(
            r'https?://careers\.wbd\.com/[^"\\s]+|/global/en/job/[^"\\s]+|/job/[^"\\s]+',
            raw,
            re.I,
        ):
            u = html.unescape(m.group(0)).replace("\\/", "/")
            urls.add(urljoin(host, u))

        for url in urls:
            j = _recent_detail_job(src, url)
            if j and j.id not in seen:
                seen.add(j.id)
                out.append(j)

        if out:
            return out

    # Safe fallback: Phenom also publishes searchable HTML pages.
    return _crawl_rendered_job_board(
        src,
        [
            "https://careers.wbd.com/cnnjobs",
            "https://careers.wbd.com/global/en/search-results",
            src["URL"],
        ],
        allow_hosts={"careers.wbd.com"},
        max_pages=60,
        max_jobs=2000,
    )


def _ukg_embedded_job(src, url, payload):
    """Validate employer-provided UKG data without executing JavaScript."""
    if not isinstance(payload, dict) or payload.get("OpportunityIsClosed") is True:
        return None
    parts = _ukg_parts(url)
    oid = (parse_qs(urlparse(url).query).get("opportunityId") or [""])[0]
    if not parts or clean(payload.get("Id")).lower() != oid.lower():
        return None
    membership = next((
        item for item in payload.get("JobBoardMemberships", [])
        if isinstance(item, dict)
        and clean(item.get("JobBoardId")).lower() == parts[2].lower()
        and item.get("PublishedExternal") is True
    ), None)
    if not membership:
        return None
    posted = pdate(membership.get("ExternalPostedDate") or payload.get("PostedDate"))
    title = clean(payload.get("Title"))
    desc = format_description(payload.get("Description"))
    employment = (
        "Full Time" if payload.get("FullTime") is True
        else "Part Time" if payload.get("FullTime") is False else ""
    )
    role_type = jobtype(title, employment)
    if (
        not posted or (posted < CUTOFF and clean(src.get("Company", "")).casefold() not in LIVE_JOB_BOARD_COMPANIES) or not title
        or not job_is_fresh_date(posted, role_type, src["Company"])
        or len(strip_html(desc)) < 200
    ):
        return None
    address, location_name = None, ""
    for location in payload.get("Locations") or []:
        candidate = location.get("Address") or {}
        country = clean((candidate.get("Country") or {}).get("Code")).upper()
        if country in {"US", "USA", "CA", "CAN"}:
            address = candidate
            location_name = clean(location.get("LocalizedName"))
            break
    if address is None:
        return None
    country = clean((address.get("Country") or {}).get("Code")).upper()
    city = clean(address.get("City"))
    if not city and location_name.lower() in {"nationwide", "remote", "multiple locations"}:
        city = location_name
    state = clean((address.get("State") or {}).get("Code"))
    location_type = payload.get("JobLocationType")
    if not isinstance(location_type, str):
        location_type = ""
    return Job(
        clean(payload.get("RequisitionNumber")) or oid, title, src["Company"],
        desc, posted, role_type,
        "Internships" if role_type == "Internship"
        else category(title, desc, src.get("Industry", ""), src["Company"]),
        url.split("#", 1)[0], src["URL"], src["URL"], "",
        normalize_work_arrangement(desc, location_type),
        city, state, "CA" if country in {"CA", "CAN"} else "US",
    )


def job_is_fresh_date(posted, role_type, company=""):
    if clean(company).casefold() in LIVE_JOB_BOARD_COMPANIES:
        return bool(posted and posted <= TODAY)
    return bool(posted and 0 <= (TODAY - posted).days < retention_days(role_type))


def gray_direct(src):
    """Use Gray's public widget API, then verify each fresh UKG detail."""
    from concurrent.futures import ThreadPoolExecutor, as_completed

    parts = _ukg_parts(src["URL"])
    if not parts:
        raise RuntimeError("Gray UKG board not inferable")
    base, tenant, board = parts
    board_root = f"{base}/{tenant}/JobBoard/{board}"
    payload = req("GET", "https://graymedia.com/careers/careers_api_v2.php", params={
        "limit": 0, "offset": 0, "sort_order": "desc", "searchWhat": "",
        "searchWhere": "", "searchJobLocation": "", "searchJobCategory": "",
        "searchSchedule": "", "searchJobLocationType": "",
    }).json()
    if not isinstance(payload, list):
        raise RuntimeError("Gray careers API returned an unexpected inventory")

    candidates, arrangements = {}, {}
    for row in payload:
        if not isinstance(row, dict) or row.get("status") != "Published":
            continue
        oid = clean(row.get("external_id"))
        if not re.fullmatch(r"[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}", oid, re.I):
            continue
        posted = pdate(row.get("external_posted_date"))
        role_type = jobtype(clean(row.get("title")))
        if not posted or not job_is_fresh_date(posted, role_type, src["Company"]):
            continue
        published_here = any(
            item.get("is_published_external") is True
            and _ukg_parts(clean(item.get("recruiting_apply_url"))) == parts
            for item in row.get("job_boards") or [] if isinstance(item, dict)
        )
        if published_here:
            candidates[oid.lower()] = f"{board_root}/OpportunityDetail?opportunityId={oid}"
            explicit_type = row.get("job_location_type")
            if explicit_type in {"remote", "hybrid", "on-site"}:
                arrangements[oid.lower()] = {
                    "remote": "Remote", "hybrid": "Hybrid", "on-site": "On-Site",
                }[explicit_type]
    if len(candidates) > 400:
        raise RuntimeError(f"Gray fresh inventory exceeds bounded detail budget: {len(candidates)}")

    def fetch_one(url):
        response = _req_raw("GET", url, timeout=12, tries=2)
        return _ukg_detail(src, url, response.text)

    jobs, failed_urls = [], []
    with ThreadPoolExecutor(max_workers=6) as pool:
        futures = {pool.submit(fetch_one, url): url for url in candidates.values()}
        for future in as_completed(futures):
            try:
                job = future.result()
                if job:
                    jobs.append(job)
            except Exception:
                failed_urls.append(futures[future])
    # Retry only failed details once with a longer timeout and smaller pool.
    failures = 0
    if failed_urls:
        def retry_one(url):
            response = _req_raw("GET", url, timeout=20, tries=2)
            return _ukg_detail(src, url, response.text)
        with ThreadPoolExecutor(max_workers=2) as pool:
            futures = [pool.submit(retry_one, url) for url in failed_urls]
            for future in as_completed(futures):
                try:
                    job = future.result()
                    if job:
                        jobs.append(job)
                except Exception:
                    failures += 1
    print(f"Gray API: inventory={len(payload)} fresh={len(candidates)} parsed={len(jobs)} request_failures={failures}")
    if failures:
        raise RuntimeError(f"Gray detail collection incomplete: {failures} unresolved requests")
    if candidates and not jobs:
        raise RuntimeError("Gray fresh postings could not be validated from UKG details")
    for job in jobs:
        oid = (parse_qs(urlparse(job.url).query).get("opportunityId") or [""])[0].lower()
        if oid in arrangements:
            job.work_arrangement = arrangements[oid]
    return sorted(jobs, key=lambda job: job.id)




V17_TARGETS = {
    "siriusxm",
    "townsquare media",
    "nbcuniversal",
    "tegna",
    "cumulus media",
}


def _v17_samehost_details(src, starts, hosts, max_pages=120, max_jobs=4000):
    """Aggressive but bounded public-board discovery for v17 targets."""
    hosts = {h.lower().replace("www.", "") for h in hosts}
    queue = list(dict.fromkeys(starts))
    seen_pages = set()
    details = set()

    while queue and len(seen_pages) < max_pages and len(details) < max_jobs:
        page = queue.pop(0)
        key = page.rstrip("/")
        if key in seen_pages:
            continue
        seen_pages.add(key)

        try:
            r = req("GET", page)
        except Exception:
            continue

        final_url = str(getattr(r, "url", "") or page)
        soup = BeautifulSoup(r.text, "html.parser")
        raw = html.unescape(r.text or "").replace("\\/", "/")

        def consider(h):
            h = urljoin(final_url, h)
            hp = urlparse(h)
            host = hp.netloc.lower().replace("www.", "")
            if host not in hosts:
                return
            low = hp.path.lower()
            q = hp.query.lower()

            detailish = (
                re.search(r"/jobs?/\d+(?:/|$)", low)
                or re.search(r"/job/[^/?#]+", low)
                or "/jobdetails/" in low
                or "/job-detail/" in low
                or "/jobdescription/" in low
                or re.search(r"/careers/jobs/[^/?#]+", low)
                or ("jobid=" in q and not re.search(r"(search|results)", low))
            )
            if detailish and h.rstrip("/") != final_url.rstrip("/"):
                details.add(h.split("#", 1)[0])

        for a in soup.find_all("a", href=True):
            consider(a["href"])
            h = urljoin(final_url, a["href"])
            hp = urlparse(h)
            host = hp.netloc.lower().replace("www.", "")
            if host not in hosts:
                continue
            label = clean(a.get_text(" ")).lower()
            if (
                re.search(r"\b(next|more jobs|view more|older|load more)\b", label)
                or re.search(r"[?&](page|p|start|offset|from|pageindex)=\d+", h, re.I)
                or re.search(r"/page/\d+", hp.path.lower())
            ):
                if h.rstrip("/") not in seen_pages:
                    queue.append(h)

        for m in re.finditer(r'https?://[^"\'<>\s]+', raw):
            consider(m.group(0).rstrip(".,);"))

        # Relative URLs embedded in JSON/state.
        for m in re.finditer(
            r'["\']((?:/[^"\']*)?(?:/jobs?/\d+|/job/[^"\'?#]+|/careers/jobs/[^"\'?#]+)[^"\']*)["\']',
            raw,
            re.I,
        ):
            consider(m.group(1))

    out, seen_ids = [], set()
    for url in sorted(details):
        try:
            rr = req("GET", url)
            final_url = str(getattr(rr, "url", "") or url)
            j = _job_from_detail(src, final_url, rr.text)
            if not j:
                j = _direct_board_job(src, final_url, rr.text)
            if j and j.id not in seen_ids:
                seen_ids.add(j.id)
                out.append(j)
        except Exception:
            continue
    return out



def _siriusxm_location_parts(raw_city="", raw_state="", raw_country=""):
    """Normalize SiriusXM/Phenom location strings into JBoard city/state/country.

    SiriusXM can return values such as:
      Lewisville, Texas, United States
      Chicago, Illinois, United States / New York, New York, United States
      Bucharest, UNAVAILABLE, Romania
      UNAVAILABLE, New York, United States / UNAVAILABLE, Georgia, United States

    JBoard has one city/state/country tuple, so for multi-location jobs we use
    the first listed location and discard literal UNAVAILABLE placeholders.
    """
    state_names = {
        "Alabama":"AL","Alaska":"AK","Arizona":"AZ","Arkansas":"AR",
        "California":"CA","Colorado":"CO","Connecticut":"CT","Delaware":"DE",
        "Florida":"FL","Georgia":"GA","Hawaii":"HI","Idaho":"ID","Illinois":"IL",
        "Indiana":"IN","Iowa":"IA","Kansas":"KS","Kentucky":"KY","Louisiana":"LA",
        "Maine":"ME","Maryland":"MD","Massachusetts":"MA","Michigan":"MI",
        "Minnesota":"MN","Mississippi":"MS","Missouri":"MO","Montana":"MT",
        "Nebraska":"NE","Nevada":"NV","New Hampshire":"NH","New Jersey":"NJ",
        "New Mexico":"NM","New York":"NY","North Carolina":"NC","North Dakota":"ND",
        "Ohio":"OH","Oklahoma":"OK","Oregon":"OR","Pennsylvania":"PA",
        "Rhode Island":"RI","South Carolina":"SC","South Dakota":"SD",
        "Tennessee":"TN","Texas":"TX","Utah":"UT","Vermont":"VT","Virginia":"VA",
        "Washington":"WA","West Virginia":"WV","Wisconsin":"WI","Wyoming":"WY",
        "District of Columbia":"DC","Washington, DC":"DC",
    }
    country_map = {
        "United States":"US","USA":"US","US":"US",
        "United Kingdom":"GB","UK":"GB","Great Britain":"GB",
        "Romania":"RO","Ireland":"IE","Canada":"CA",
        "Germany":"DE","France":"FR","Netherlands":"NL",
        "Belgium":"BE","Spain":"ES","Italy":"IT","Australia":"AU",
    }

    raw_city = clean(raw_city)
    raw_state = clean(raw_state)
    raw_country = clean(raw_country)

    # First listed location is authoritative for JBoard's single-location fields.
    first = raw_city.split(" / ", 1)[0].strip()

    # If generic parsing already returned city/state/country separately and city
    # is not a compound SiriusXM location, keep those values after normalization.
    if "," not in first and first and first.upper() != "UNAVAILABLE":
        city = first
        state = state_names.get(raw_state, raw_state if re.fullmatch(r"[A-Z]{2}", raw_state) else "")
        country = country_map.get(raw_country, raw_country if re.fullmatch(r"[A-Z]{2}", raw_country) else "US")
        return city, state, country

    parts = [clean(x) for x in first.split(",")]
    parts = [x for x in parts if x]

    city = ""
    state = ""
    country = ""

    if len(parts) >= 3:
        city_part = parts[0]
        state_part = parts[1]
        country_part = ", ".join(parts[2:])
        city = "" if city_part.upper() == "UNAVAILABLE" else city_part
        state = "" if state_part.upper() == "UNAVAILABLE" else state_names.get(state_part, state_part if re.fullmatch(r"[A-Z]{2}", state_part) else "")
        country = country_map.get(country_part, country_part if re.fullmatch(r"[A-Z]{2}", country_part) else "")
    elif len(parts) == 2:
        # Covers e.g. "London, United Kingdom" or "Bucharest, Romania".
        city = "" if parts[0].upper() == "UNAVAILABLE" else parts[0]
        if parts[1] in state_names:
            state = state_names[parts[1]]
            country = "US"
        else:
            country = country_map.get(parts[1], parts[1] if re.fullmatch(r"[A-Z]{2}", parts[1]) else "")
    elif len(parts) == 1:
        city = "" if parts[0].upper() == "UNAVAILABLE" else parts[0]

    # Fill from separately parsed fields when useful.
    if not state:
        state = state_names.get(raw_state, raw_state if re.fullmatch(r"[A-Z]{2}", raw_state) else "")
    if not country:
        country = country_map.get(raw_country, raw_country if re.fullmatch(r"[A-Z]{2}", raw_country) else "")
    if not country:
        country = "US" if state else ""

    return city, state, country


def siriusxm_v17(src):
    """SiriusXM direct Jibe/Phenom API collector.

    v67 replaces the v65-v66 browser discovery crawl with SiriusXM's own public
    /api/jobs endpoint. We try ordinary HTTP first. If SiriusXM requires a
    browser-established session, Playwright is used only once to bootstrap the
    careers page and fetch the API; we do not crawl category/location pages.

    The API is the source of job IDs, titles, descriptions, posting metadata,
    locations, employment type, and SiriusXM work-mode metadata. Canonical
    individual job-detail URLs remain the JBoard apply URLs.
    """
    host = "https://careers.siriusxm.com"
    api_base = host + "/api/jobs"
    out = []
    seen = set()
    diag = []

    def d(msg):
        diag.append(str(msg))

    def scalars(obj, prefix=""):
        """Yield flattened scalar key/value pairs from nested API data."""
        if isinstance(obj, dict):
            for k, v in obj.items():
                p = f"{prefix}.{k}" if prefix else str(k)
                yield from scalars(v, p)
        elif isinstance(obj, list):
            for i, v in enumerate(obj):
                yield from scalars(v, f"{prefix}[{i}]")
        elif obj is not None:
            yield prefix.lower(), clean(str(obj))

    def pick_by_keys(obj, key_patterns):
        for k, v in scalars(obj):
            if any(re.search(p, k, re.I) for p in key_patterns) and v:
                return v
        return ""

    def all_by_keys(obj, key_patterns):
        vals = []
        for k, v in scalars(obj):
            if any(re.search(p, k, re.I) for p in key_patterns) and v and v not in vals:
                vals.append(v)
        return vals

    def posted_date(data):
        patterns = [
            r"(?:^|\.)(?:date_posted|dateposted|posted_date|posteddate)$",
            r"(?:^|\.)(?:posting_date|postingdate)$",
            r"(?:^|\.)(?:publish_date|publisheddate|published_date)$",
            r"(?:^|\.)(?:created_date|createddate)$",
            r"(?:^|\.)(?:open_date|opendate)$",
        ]
        for v in all_by_keys(data, patterns):
            pd = pdate(v)
            if pd:
                return pd
        return None

    def explicit_work_mode(data, description=""):
        # Prefer SiriusXM/Jibe structured metadata, never generic benefits text.
        meta_vals = all_by_keys(
            data,
            [
                r"work.*(?:mode|model|arrangement|location|type)",
                r"(?:flex|remote|hybrid).*type",
                r"workplace",
                r"location_type",
                r"work_location_type",
                r"tags",
            ],
        )
        meta = " | ".join(meta_vals).lower()
        if re.search(r"\boffice[\s_-]*first\b", meta):
            return "On-Site"
        if re.search(r"\bhybrid\b", meta):
            return "Hybrid"
        if re.search(r"\bremote\b", meta):
            return "Remote"

        # Fall back only to explicit role-level wording using the conservative
        # global classifier introduced in v64.
        return normalize_work_arrangement(description, "")

    def employment_type(data, title, description):
        meta = " ".join(
            all_by_keys(
                data,
                [
                    r"employment.*type",
                    r"job.*type",
                    r"schedule.*type",
                    r"position.*type",
                    r"tags",
                ],
            )
        )
        low = meta.lower()
        if "intern" in clean(title).lower():
            return "Internship"
        if re.search(r"\bpart[\s_-]*time\b", low):
            return "Part Time"
        if re.search(r"\b(full[\s_-]*time|regular employee full)\b", low):
            return "Full Time"
        if re.search(r"\b(contract|contractor)\b", low):
            return "Contract"
        if re.search(r"\btemporary\b", low):
            return "Temporary"
        return jobtype(title, meta + " " + description[:2500])

    def location_parts(data):
        # Jibe exposes both normal geographic data and internal display labels
        # such as "CA - Los Angeles - Sycamore Ave". Normalize those labels to
        # the actual city while retaining state/country separately.
        candidates = all_by_keys(
            data,
            [
                r"(?:^|\.)(?:location|location_name|locationname|display_location|displaylocation)$",
                r"(?:^|\.)locations(?:\[\d+\])?(?:\.name)?$",
                r"(?:^|\.)address(?:\.name)?$",
            ],
        )

        city = pick_by_keys(data, [r"(?:^|\.)(?:city|locality)$"])
        state = pick_by_keys(data, [r"(?:^|\.)(?:state|region|province)$"])
        country = pick_by_keys(data, [r"(?:^|\.)(?:country|country_name|countryname)$"])

        compound = ""
        for val in candidates:
            if val:
                compound = val
                # Prefer a meaningful display location over generic fields.
                if "," in val or " / " in val or " - " in val:
                    break

        raw = clean(compound or city)

        # SiriusXM/Jibe common display labels:
        #   CA - Los Angeles - Sycamore Ave
        #   TX - Lewisville - Highland Dr
        #   NY - New York - 1221 Ave of Americas
        #   RO - Bucharest - AFI Park Floreasca
        #   UK - London - Swan House
        #   Remote - New York
        #
        # Keep only the actual city portion for JBoard.
        if " - " in raw:
            parts = [clean(x) for x in raw.split(" - ") if clean(x)]
            if parts:
                first = parts[0].upper()
                if first == "REMOTE":
                    # Keep geographic city while work_arrangement carries Remote.
                    raw = parts[1] if len(parts) > 1 else ""
                elif re.fullmatch(r"[A-Z]{2,3}", first):
                    # Prefix is state/country code; second token is city.
                    raw = parts[1] if len(parts) > 1 else ""
                elif len(parts) >= 2 and parts[0].lower() in {
                    "united states", "united kingdom", "romania", "ireland"
                }:
                    raw = parts[1]

        c, s, co = _siriusxm_location_parts(raw, state, country)

        # Preserve API-provided state/country when the cleaned city no longer
        # contains those components.
        if state:
            state_map = {
                "california":"CA","colorado":"CO","connecticut":"CT","florida":"FL",
                "georgia":"GA","illinois":"IL","indiana":"IN","maryland":"MD",
                "massachusetts":"MA","michigan":"MI","nevada":"NV","new jersey":"NJ",
                "new york":"NY","north carolina":"NC","ohio":"OH","oregon":"OR",
                "tennessee":"TN","texas":"TX","virginia":"VA","washington":"WA",
                "west virginia":"WV","washington, dc":"DC","district of columbia":"DC"
            }
            sv = clean(state)
            s = state_map.get(sv.lower(), sv if re.fullmatch(r"[A-Z]{2}", sv.upper()) else s)
            if re.fullmatch(r"[A-Z]{2}", sv.upper()):
                s = sv.upper()

        if country:
            cv = clean(country).lower()
            country_map = {
                "united states":"US","usa":"US","us":"US",
                "united kingdom":"GB","uk":"GB","gb":"GB",
                "romania":"RO","ro":"RO",
                "ireland":"IE","ie":"IE",
                "canada":"CA","ca":"CA",
            }
            co = country_map.get(cv, co)

        return c, s, co

    def category_fix(title, description, jt):
        if jt == "Internship":
            return "Internships"

        tl = clean(title).lower()
        if re.search(r"\b(noc|network operations center)\b", tl):
            return "Engineering"
        if re.search(r"\bmajor accounts?\b", tl):
            return "Sales & Marketing"
        if re.search(r"\bbusiness insights?\b", tl):
            return "Digital"

        return category(title, description, src["Industry"], src["Company"])

    def fetch_page_http(page_num):
        url = (
            f"{api_base}?page={page_num}&sortBy=relevance&descending=false"
            f"&internal=false&limit=100"
        )
        rr = req(
            "GET",
            url,
            headers={
                "Accept": "application/json, text/plain, */*",
                "Referer": host + "/careers/jobs",
                "X-Requested-With": "XMLHttpRequest",
            },
        )
        return rr.json(), url

    def fetch_all_browser():
        """One-page browser bootstrap fallback; no category/location crawling."""
        if sync_playwright is None:
            raise RuntimeError("Playwright unavailable for SiriusXM API bootstrap")

        payloads = []
        with sync_playwright() as p:
            browser = p.chromium.launch(headless=True)
            page = browser.new_page(
                user_agent=(
                    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                    "AppleWebKit/537.36 (KHTML, like Gecko) "
                    "Chrome/152.0.0.0 Safari/537.36"
                )
            )
            page.goto(host + "/careers/jobs", wait_until="domcontentloaded", timeout=60000)
            try:
                page.wait_for_load_state("networkidle", timeout=15000)
            except Exception:
                page.wait_for_timeout(4000)

            api_page = 1
            prior_ids = set()
            while api_page <= 30:
                url = (
                    f"{api_base}?page={api_page}&sortBy=relevance&descending=false"
                    f"&internal=false&limit=100"
                )
                resp = page.request.get(
                    url,
                    headers={
                        "Accept": "application/json, text/plain, */*",
                        "Referer": host + "/careers/jobs",
                    },
                    timeout=30000,
                )
                if resp.status != 200:
                    raise RuntimeError(f"SiriusXM API browser HTTP {resp.status}")
                payload = resp.json()
                jobs = payload.get("jobs") or []
                ids = set()
                for item in jobs:
                    data = item.get("data", item) if isinstance(item, dict) else {}
                    jid = clean(str(data.get("slug") or data.get("req_id") or ""))
                    if jid:
                        ids.add(jid)
                payloads.append((payload, url))
                d(f"API_BROWSER page={api_page} jobs={len(jobs)}")
                if not jobs or (ids and ids.issubset(prior_ids)):
                    break
                prior_ids |= ids
                total = payload.get("totalCount")
                if isinstance(total, int) and len(prior_ids) >= total:
                    break
                api_page += 1

            browser.close()
        return payloads

    d("SIRIUSXM DIRECT API v68")
    d(f"source={src.get('URL','')}")

    payloads = []
    try:
        prior_ids = set()
        for page_num in range(1, 31):
            payload, url = fetch_page_http(page_num)
            jobs = payload.get("jobs") or []
            ids = set()
            for item in jobs:
                data = item.get("data", item) if isinstance(item, dict) else {}
                jid = clean(str(data.get("slug") or data.get("req_id") or ""))
                if jid:
                    ids.add(jid)
            payloads.append((payload, url))
            d(f"API_HTTP page={page_num} jobs={len(jobs)}")
            if not jobs or (ids and ids.issubset(prior_ids)):
                break
            prior_ids |= ids
            total = payload.get("totalCount")
            if isinstance(total, int) and len(prior_ids) >= total:
                break
    except Exception as e:
        d(f"API_HTTP_ERROR {type(e).__name__}:{e}")
        payloads = []
        try:
            payloads = fetch_all_browser()
        except Exception as be:
            d(f"API_BROWSER_ERROR {type(be).__name__}:{be}")

    raw_jobs = []
    for payload, api_url in payloads:
        for item in payload.get("jobs") or []:
            if isinstance(item, dict):
                raw_jobs.append(item.get("data", item))

    d(f"API_RECORDS={len(raw_jobs)}")

    for data in raw_jobs:
        try:
            jid = clean(str(data.get("slug") or data.get("req_id") or data.get("id") or ""))
            # Real SiriusXM requisition IDs are short numeric slugs. Reject the
            # unrelated long numeric values that polluted v66 browser discovery.
            if not re.fullmatch(r"\d{4,8}", jid):
                continue
            if jid in seen:
                continue

            title = clean(str(data.get("title") or pick_by_keys(data, [r"(?:^|\.)title$"])))
            desc_html = str(
                data.get("description")
                or pick_by_keys(data, [r"(?:^|\.)description$"])
                or ""
            )
            desc = format_description(desc_html)

            if not title or len(desc) < 150:
                continue

            pd = posted_date(data)
            if not pd:
                # Preserve the v66 policy for an API-listed currently open job
                # when SiriusXM does not publish a reliable posting date.
                pd = TODAY
            if pd < CUTOFF:
                continue

            jt = employment_type(data, title, desc)
            cat = category_fix(title, desc, jt)
            city, state, country = location_parts(data)
            wa = explicit_work_mode(data, desc)

            canonical = f"{host}/careers/jobs/{jid}"

            # Employer deadline, if SiriusXM exposes one, may shorten MJR expiry.
            employer_deadline = None
            for v in all_by_keys(
                data,
                [
                    r"(?:^|\.)(?:expiration_date|expirationdate|closing_date|closingdate)$",
                    r"(?:^|\.)(?:apply_by|applyby|deadline)$",
                ],
            ):
                employer_deadline = pdate(v)
                if employer_deadline:
                    break

            j = Job(
                jid,
                title,
                src["Company"],
                desc,
                pd,
                jt,
                cat,
                canonical,
                src["URL"],
                "https://www.siriusxm.com/",
                "",
                wa,
                city,
                state,
                country or "",
                employer_deadline,
            )

            seen.add(jid)
            out.append(j)
            if len(out) <= 60:
                d(
                    f"ACCEPT {jid} title={j.title} type={j.jobtype} "
                    f"cat={j.category} loc={j.city},{j.state},{j.country} "
                    f"wa={j.work_arrangement} date={j.date}"
                )
        except Exception as e:
            d(f"PARSE_ERROR {type(e).__name__}:{e}")

    d(f"FINAL={len(out)}")
    Path("mjr-siriusxm-diagnostic-v68.txt").write_text(
        "\n".join(diag) + "\n", encoding="utf-8"
    )
    return out



def townsquare_greenhouse(src):
    """Collect Townsquare jobs directly from Greenhouse's public API.

    Townsquare's branded careers page is dynamic, and the old same-host collector
    no longer sees its job cards. Townsquare has used both `townsquaremedia` and
    `townsquare` Greenhouse board identifiers, so try both and de-duplicate.
    """
    out = []
    seen = set()
    boards = ["townsquaremedia", "townsquare"]

    for board in boards:
        try:
            d = req(
                "GET",
                f"https://boards-api.greenhouse.io/v1/boards/{board}/jobs?content=true",
            ).json()
        except Exception:
            continue

        for item in d.get("jobs", []):
            jid = str(item.get("id") or "")
            if not jid or jid in seen:
                continue

            posted = pdate(item.get("created_at")) or pdate(item.get("updated_at"))
            if not posted or posted < CUTOFF:
                continue

            title = clean(item.get("title"))
            desc = format_description(item.get("content"))
            loc = clean((item.get("location") or {}).get("name"))
            apply_url = clean(item.get("absolute_url"))
            company = clean(src.get("Company", "Townsquare Media"))

            # Division attribution must come from strong job-level signals, not a
            # passing mention of Ignite/Interactive in generic Townsquare copy.
            title_l = title.lower()
            desc_text = strip_html(desc)
            lead_text = desc_text[:1800].lower()

            ignite_signal = (
                "townsquare ignite" in title_l
                or re.search(
                    r"\b(?:join|about|team|division|department|role at|position with)\s+"
                    r"(?:the\s+)?townsquare ignite\b",
                    lead_text,
                )
            )
            interactive_signal = (
                "townsquare interactive" in title_l
                or re.search(
                    r"\b(?:join|about|team|division|department|role at|position with)\s+"
                    r"(?:the\s+)?townsquare interactive\b",
                    lead_text,
                )
            )

            if ignite_signal:
                company = "Townsquare Ignite"
            elif interactive_signal:
                company = "Townsquare Interactive"
            else:
                company = "Townsquare Media"

            seen.add(jid)
            out.append(
                Job(
                    f"townsquare-{jid}",
                    title,
                    company,
                    desc,
                    posted,
                    jobtype(title, desc),
                    category(title, desc, "Radio", company),
                    apply_url,
                    src.get("URL", "https://careers.townsquaremedia.com/job-openings/"),
                    "https://careers.townsquaremedia.com/",
                    "",
                    normalize_work_arrangement(desc, loc, title),
                    loc,
                    "",
                    infer_country(loc, company, desc),
                )
            )

    print(f"Townsquare Greenhouse: {len(out)} current jobs")
    return out


def townsquare_v17(src):
    return _v17_samehost_details(
        src,
        [
            "https://careers.townsquaremedia.com/job-openings",
            src["URL"],
        ],
        {"careers.townsquaremedia.com", "townsquaremedia.com"},
        max_pages=120,
        max_jobs=3000,
    )


def smartrecruiters_v17(src, company_id=None):
    """Collect a public SmartRecruiters board through its postings API efficiently.

    SmartRecruiters list results already contain releasedDate and location.
    Filter the public inventory to MJR's freshness window at the list endpoint,
    reject non-US/Canada summaries before detail retrieval, and fetch details
    only for jobs that can actually enter the feed. This keeps large boards well
    below the crawler's per-domain request safety cap.
    """
    if not company_id:
        match = re.search(r"(?:jobs|careers)\.smartrecruiters\.com/([^/?#]+)", src.get("URL", ""), re.I)
        if not match:
            raise ValueError(f"Could not determine SmartRecruiters company ID for {src.get('Company', '')}")
        company_id = match.group(1)
    endpoint = f"https://api.smartrecruiters.com/v1/companies/{company_id}/postings"
    out = []
    seen_ids = set()
    offset = 0
    limit = 100
    rows_checked = 0
    details_fetched = 0
    stale_or_invalid = 0
    foreign = 0
    live_board = clean(src.get("Company", "")).casefold() in LIVE_JOB_BOARD_COMPANIES
    released_after = CUTOFF.isoformat() + "T00:00:00.000Z"

    query = parse_qs(urlparse(src["URL"]).query)
    department = next(iter(query.get("department", [])), "")
    department_filter = {"department": department} if department else {}
    while offset < 5000:
        payload = req(
            "GET",
            endpoint,
            params={
                "limit": str(limit),
                "offset": str(offset),
                "destination": "PUBLIC",
                **({} if live_board else {"releasedAfter": released_after}),
                **department_filter,
            },
        ).json()
        rows = payload.get("content", []) if isinstance(payload, dict) else []
        if not rows:
            break

        for summary in rows:
            if not isinstance(summary, dict):
                continue
            rows_checked += 1

            jid = clean(str(summary.get("id") or ""))
            if not jid or jid in seen_ids:
                continue
            seen_ids.add(jid)

            # List objects contain releasedDate and location. Reject anything
            # outside MJR's scope before spending a detail request.
            pd = pdate(summary.get("releasedDate"))
            if not pd or (pd < CUTOFF and not live_board):
                stale_or_invalid += 1
                continue

            sloc = summary.get("location") or {}
            if not isinstance(sloc, dict):
                sloc = {}
            country_raw = clean(str(
                sloc.get("countryCode")
                or sloc.get("country")
                or ""
            )).upper()
            if country_raw in {"US", "USA", "UNITED STATES", "UNITED STATES OF AMERICA"}:
                summary_country = "US"
            elif country_raw in {"CA", "CANADA"}:
                summary_country = "CA"
            else:
                # SmartRecruiters supplies explicit country data. Do not let
                # NBCUniversal's US employer identity turn an international
                # city into a guessed US job.
                foreign += 1
                continue

            detail = summary
            ref = clean(str(summary.get("ref") or ""))
            if ref:
                try:
                    detail = req("GET", ref).json()
                    details_fetched += 1
                except Exception:
                    detail = summary
            if not isinstance(detail, dict):
                continue

            title = clean(str(detail.get("name") or summary.get("name") or ""))
            if not title:
                continue

            location_obj = detail.get("location") or sloc
            if not isinstance(location_obj, dict):
                location_obj = {}
            city = clean(str(location_obj.get("city") or ""))
            state = clean(str(
                location_obj.get("regionCode")
                or location_obj.get("region")
                or ""
            ))
            full_location = clean(str(
                location_obj.get("fullLocation")
                or ", ".join(x for x in [
                    city, state, location_obj.get("country")
                ] if x)
            ))
            detail_country_raw = clean(str(
                location_obj.get("countryCode")
                or location_obj.get("country")
                or ""
            )).upper()
            if detail_country_raw in {"US", "USA", "UNITED STATES", "UNITED STATES OF AMERICA"}:
                country = "US"
            elif detail_country_raw in {"CA", "CANADA"}:
                country = "CA"
            else:
                country = summary_country

            sections = ((detail.get("jobAd") or {}).get("sections") or {})
            desc_parts = []
            if isinstance(sections, dict):
                for section in sections.values():
                    if isinstance(section, dict) and section.get("text"):
                        desc_parts.append(str(section.get("text")))
            desc = format_description("".join(desc_parts))
            if len(strip_html(desc)) < 200:
                continue

            apply_url = clean(str(
                detail.get("applyUrl")
                or detail.get("postingUrl")
                or summary.get("applyUrl")
                or summary.get("postingUrl")
                or f"https://jobs.smartrecruiters.com/{company_id}/{jid}"
            ))
            employment_obj = detail.get("typeOfEmployment") or summary.get("typeOfEmployment") or {}
            employment = clean(str(
                employment_obj.get("label", "")
                if isinstance(employment_obj, dict)
                else employment_obj or ""
            ))
            remote = bool(location_obj.get("remote"))
            hybrid = bool(location_obj.get("hybrid"))
            work = (
                "Remote" if remote
                else "Hybrid" if hybrid
                else normalize_work_arrangement(desc, full_location, title)
            )

            out.append(Job(
                jid,
                title,
                src["Company"],
                desc,
                pd,
                jobtype(title, employment),
                category(title, desc, src["Industry"], src["Company"]),
                apply_url,
                src["URL"],
                f"https://jobs.smartrecruiters.com/{company_id}",
                "",
                work,
                city or full_location,
                state,
                country,
            ))

        total = payload.get("totalFound") if isinstance(payload, dict) else None
        offset += len(rows)
        if len(rows) < limit or (isinstance(total, int) and offset >= total):
            break

    PUBLIC_BOARD_ENUMERATION[clean(src["Company"]).lower()] = rows_checked

    print(
        f"{src['Company']} SmartRecruiters: rows_checked={rows_checked} "
        f"unique={len(seen_ids)} details={details_fetched} "
        f"foreign={foreign} stale_or_invalid={stale_or_invalid} "
        f"fresh_us_ca={len(out)}"
    )
    return out


def nbcuniversal_v17(src):
    return smartrecruiters_v17(src, "NBCUniversal3")


def tegna_v17(src):
    return _v17_samehost_details(
        src,
        [
            "https://www.tegna.com/explore-careers",
            src["URL"],
        ],
        {"tegna.com"},
        max_pages=120,
        max_jobs=3000,
    )


def cumulus_v17(src):
    """Fast Cumulus collector.

    Cumulus's Jibe listing/API can be blocked to automated clients. Never probe
    requisition IDs sequentially: that made targeted/full crawls unacceptably
    slow. Try the bounded public API once, then the existing same-host discovery
    path. If neither enumerates jobs, return zero and leave the source flagged
    for review rather than delaying the entire crawl.
    """
    host = "https://jobs.cumulusmedia.com"
    api = host + "/api/jobs"
    detail_urls = set()
    prior_ids = set()

    try:
        for page_num in range(1, 6):
            rr = req(
                "GET",
                (
                    f"{api}?page={page_num}&sortBy=relevance&descending=false"
                    f"&internal=false&limit=100"
                ),
                headers={
                    "Accept": "application/json, text/plain, */*",
                    "Referer": host + "/jobs",
                    "X-Requested-With": "XMLHttpRequest",
                },
            )
            payload = rr.json()
            rows = payload.get("jobs") or [] if isinstance(payload, dict) else []
            ids = set()
            for item in rows:
                if not isinstance(item, dict):
                    continue
                data = item.get("data", item)
                if not isinstance(data, dict):
                    continue
                jid = clean(str(
                    data.get("slug") or data.get("req_id")
                    or data.get("id") or data.get("jobId") or ""
                ))
                if re.fullmatch(r"\d{3,10}", jid):
                    ids.add(jid)
                    detail_urls.add(f"{host}/jobs/{jid}?lang=en-us")
            print(f"Cumulus Jibe API page={page_num} rows={len(rows)} ids={len(ids)}")
            if not rows or (ids and ids.issubset(prior_ids)):
                break
            prior_ids |= ids
            total = payload.get("totalCount") if isinstance(payload, dict) else None
            if isinstance(total, int) and len(prior_ids) >= total:
                break
    except Exception as e:
        print(f"Cumulus Jibe API unavailable: {type(e).__name__}: {clean(str(e))[:160]}")

    out, seen_ids = [], set()
    for url in sorted(detail_urls):
        try:
            rr = req("GET", url)
            final = str(getattr(rr, "url", "") or url)
            j = _job_from_detail(src, final, rr.text)
            if not j:
                j = _direct_board_job(src, final, rr.text)
            if j and j.id not in seen_ids:
                seen_ids.add(j.id)
                out.append(j)
        except Exception:
            continue

    if out:
        print(f"Cumulus Jibe direct: details={len(detail_urls)} parsed={len(out)}")
        return out

    return _v17_samehost_details(
        src,
        [host + "/jobs", host + "/", src["URL"]],
        {"jobs.cumulusmedia.com"},
        max_pages=20,
        max_jobs=500,
    )


V18_TARGETS = {
    "audacy",
    "dick broadcasting company",
    "hope media group",
    "nrg media",
    "weigel",
}


def _v18_icims_date(raw):
    s = html.unescape(raw or "").replace("\\/", "/")
    for pat in (
        r"(?:Date Posted|Posted Date|Posted)\s*:?\s*([A-Za-z]+\s+\d{1,2},\s+20\d{2})",
        r"(?:Date Posted|Posted Date|Posted)\s*:?\s*(\d{1,2}/\d{1,2}/20\d{2})",
        r'["\']datePosted["\']\s*:\s*["\']([^"\']+)["\']',
    ):
        m = re.search(pat, s, re.I)
        if m:
            d = pdate(strip_html(m.group(1)))
            if d:
                return d
    return None


def icims_v18(src):
    """Targeted iCIMS enumerator for Audacy.

    iCIMS search pages are server-rendered enough to enumerate requisition
    detail URLs. Detail pages are accepted only when an explicit recent
    posting date can be verified.
    """
    start = src["URL"]
    queue = [start]
    seen_pages = set()
    details = set()

    while queue and len(seen_pages) < 120 and len(details) < 4000:
        page = queue.pop(0)
        if page.rstrip("/") in seen_pages:
            continue
        seen_pages.add(page.rstrip("/"))
        try:
            r = req("GET", page)
        except Exception:
            continue

        final = str(getattr(r, "url", "") or page)
        soup = BeautifulSoup(r.text, "html.parser")
        host = urlparse(final).netloc.lower()

        for a in soup.find_all("a", href=True):
            h = urljoin(final, a["href"])
            hp = urlparse(h)
            if hp.netloc.lower() != host:
                continue
            low = hp.path.lower()
            if re.search(r"/jobs/\d+(?:/|$)", low):
                details.add(h.split("?", 1)[0])
                continue
            label = clean(a.get_text(" ")).lower()
            if (
                label in {"next", "next page", ">", "»"}
                or re.search(r"[?&](pr|page)=\d+", h, re.I)
            ):
                if h.rstrip("/") not in seen_pages:
                    queue.append(h)

        raw = html.unescape(r.text or "").replace("\\/", "/")
        for m in re.finditer(r'https?://[^"\'<>\s]+/jobs/\d+[^"\'<>\s]*', raw, re.I):
            h = m.group(0).rstrip(".,);")
            if urlparse(h).netloc.lower() == host:
                details.add(h.split("?", 1)[0])

    out, seen_ids = [], set()
    for url in sorted(details):
        try:
            rr = req("GET", url)
            final = str(getattr(rr, "url", "") or url)
            pd = _v18_icims_date(rr.text)
            if not pd or pd < CUTOFF:
                continue
            j = _job_from_detail(src, final, rr.text)
            if not j:
                j = _direct_board_job(src, final, rr.text)
            if j and j.id not in seen_ids:
                seen_ids.add(j.id)
                out.append(j)
        except Exception:
            continue
    return out


def _paylocity_board_root(url):
    """Return normalized Paylocity All-jobs board URL when possible."""
    p = urlparse(url)
    parts = [x for x in p.path.split("/") if x]
    try:
        i = next(i for i, x in enumerate(parts) if x.lower() == "jobs")
    except StopIteration:
        return url
    # Detail URL: /Recruiting/Jobs/Details/123 -> cannot infer board GUID.
    if len(parts) > i + 1 and parts[i + 1].lower() == "details":
        return url
    return url




def _paylocity_rendered_detail(src, url, raw):
    """Parse Paylocity's rendered detail view without inventing a post date."""
    soup = BeautifulSoup(raw, "html.parser")
    txt = clean(soup.get_text(" "))

    # First retain the normal structured parser whenever Paylocity exposes it.
    j = _job_from_detail(src, url, raw)
    if j:
        return j

    # Paylocity's SPA uses several labels across tenant versions. Require an
    # explicit posting date from rendered text/application state.
    normalized = html.unescape(raw or "").replace("\\/", "/")
    pd = None
    date_patterns = [
        r"(?:Date Posted|Posted Date|Posting Date|Posted On|Date)\s*:?\s*"
        r"([A-Za-z]{3,9}\s+\d{1,2},\s+20\d{2}|\d{1,2}/\d{1,2}/20\d{2}|\d{4}-\d{2}-\d{2})",
        r'["\'](?:datePosted|postedDate|postingDate|createdDate|createDate)["\']\s*:\s*["\']([^"\']+)["\']',
    ]
    for pat in date_patterns:
        m = re.search(pat, normalized if "date" in pat.lower() and "[\"\\']" in pat else txt, re.I)
        if m:
            pd = pdate(m.group(1))
            if pd:
                break
    if not pd:
        # Diagnostic only: never manufacture a date.
        print(
            f"Paylocity detail reject {src['Company']}: no_date "
            f"url={url} title={clean((soup.find('h1') or soup.find('h2') or soup.title).get_text(' ') if (soup.find('h1') or soup.find('h2') or soup.title) else '')[:100]} "
            f"text={txt[:260]}"
        )
        return None
    if pd < feed_cutoff(jobtype("", txt)) or pd > TODAY:
        print(f"Paylocity detail reject {src['Company']}: date={pd} url={url}")
        return None

    # Prefer the visible detail heading; reject board/application chrome.
    title = ""
    bad = {
        "job opportunities", "job details", "apply now", "nrg media llc",
        "careers", "employment opportunities",
    }
    for node in soup.find_all(["h1","h2","h3"]):
        cand = clean(node.get_text(" "))
        if cand and cand.lower() not in bad and 3 <= len(cand) <= 180:
            title = cand
            break
    if not title:
        m = re.search(
            r"(?:Job Title|Position Title)\s*:?\s*(.{3,180}?)(?=\s+(?:Location|Department|Date Posted|Posted Date|Job Type|$))",
            txt, re.I,
        )
        if m:
            title = clean(m.group(1))
    if not title:
        print(f"Paylocity detail reject {src['Company']}: no_title url={url} text={txt[:260]}")
        return None

    main = (
        soup.find("main")
        or soup.find(attrs={"class": re.compile(r"(job.?description|job.?detail|description)", re.I)})
        or soup
    )
    desc = format_description(str(main))
    if len(strip_html(desc)) < 200:
        print(f"Paylocity detail reject {src['Company']}: short_desc={len(strip_html(desc))} title={title[:100]} url={url}")
        return None

    loc = ""
    for pat in (
        r"(?:Job Location|Location)\s*:?\s*(.{2,100}?)(?=\s+(?:Department|Job Type|Employment Type|Date Posted|Posted Date|Apply|$))",
        r"\b([A-Z][A-Za-z .'-]+,\s*[A-Z]{2})\b",
    ):
        m = re.search(pat, txt, re.I)
        if m:
            loc = clean(m.group(1))
            break
    city = state = ""
    mm = re.match(r"(.+?),\s*([A-Z]{2})\b", loc)
    if mm:
        city, state = clean(mm.group(1)), mm.group(2).upper()
    else:
        city = loc

    m_id = re.search(r"/recruiting/jobs/details/(\d+)", url, re.I)
    jid = m_id.group(1) if m_id else hashlib.sha1(url.encode()).hexdigest()[:16]
    canonical = url.split("#",1)[0]
    return Job(
        jid, title, src["Company"], desc, pd, jobtype(title, txt),
        category(title, desc, src["Industry"], src["Company"]), canonical,
        src["URL"], src["URL"], "", normalize_work_arrangement(desc, loc or txt),
        city, state, infer_country(loc or txt, src["Company"], desc),
    )


def _paylocity_rendered_v18(src, starts):
    """Bounded Chromium fallback for Paylocity's JavaScript-only public board."""
    if sync_playwright is None:
        print(f"Paylocity rendered {src['Company']}: Playwright unavailable")
        return []
    details = set()
    rendered = {}
    board_stats = []
    try:
        with sync_playwright() as p:
            browser = p.chromium.launch(
                headless=True,
                args=["--disable-dev-shm-usage", "--no-sandbox"],
            )
            context = browser.new_context(
                user_agent=SESSION.headers.get(
                    "User-Agent",
                    "MJR-Jobs-Feed/1.0 (+https://www.mediajobsreport.com)",
                ),
                viewport={"width": 1440, "height": 1200},
            )
            page = context.new_page()
            page.set_default_timeout(20000)

            for start_url in starts[:3]:
                before = len(details)
                final_url = ""
                title = ""
                try:
                    resp = page.goto(start_url, wait_until="domcontentloaded", timeout=30000)
                    page.wait_for_timeout(3500)
                    try:
                        page.wait_for_load_state("networkidle", timeout=8000)
                    except Exception:
                        pass
                    for _ in range(5):
                        page.mouse.wheel(0, 2600)
                        page.wait_for_timeout(500)

                    final_url = page.url
                    title = clean(page.title())
                    hrefs = page.locator("a").evaluate_all(
                        "(els) => els.map(a => a.href).filter(Boolean)"
                    )
                    raw = page.content()
                    for href in hrefs:
                        if re.search(r"/recruiting/jobs/details/\d+", str(href), re.I):
                            details.add(str(href).split("#", 1)[0])
                    # Paylocity may serialize routes in its rendered application
                    # state without creating an anchor until the card is clicked.
                    raw2 = html.unescape(raw or "").replace("\\/", "/")
                    for m in re.finditer(
                        r'(?:https?://recruiting\.paylocity\.com)?'
                        r'(/recruiting/jobs/details/\d+[^"\'<>\s]*)',
                        raw2, re.I,
                    ):
                        details.add(urljoin(final_url or start_url, m.group(1)).split("#",1)[0])
                    status = getattr(resp, "status", None)
                    board_stats.append(
                        f"{status or 'no-status'} {title[:80]} final={final_url} "
                        f"hrefs={len(hrefs)} new_details={len(details)-before}"
                    )
                except Exception as e:
                    board_stats.append(f"error {type(e).__name__}: {clean(str(e))[:160]}")

            # Keep the fallback bounded; radio boards are small.
            for url in sorted(details)[:100]:
                try:
                    page.goto(url, wait_until="domcontentloaded", timeout=30000)
                    page.wait_for_timeout(1500)
                    rendered[url] = page.content()
                except Exception:
                    continue
            browser.close()
    except Exception as e:
        print(f"Paylocity rendered {src['Company']}: browser error {type(e).__name__}: {clean(str(e))[:180]}")
        return []

    out, seen_ids = [], set()
    parse_failures = 0
    stale = 0
    for url, raw in rendered.items():
        j = _paylocity_rendered_detail(src, url, raw)
        if not j:
            parse_failures += 1
            continue
        if not job_is_fresh(j):
            stale += 1
        if j.id not in seen_ids:
            seen_ids.add(j.id)
            out.append(j)

    print(
        f"Paylocity rendered {src['Company']}: "
        f"boards=[{' || '.join(board_stats)}] details={len(details)} "
        f"rendered_details={len(rendered)} parsed={len(out)} "
        f"parse_failures={parse_failures} not_fresh={stale}"
    )
    return out


def nrg_paylocity(src):
    """NRG Media Paylocity collector.

    NRG's current All board is not exposing detail cards to either the
    server-rendered or Chromium v18 discovery path. Try Paylocity's public job
    feed for the board GUID first; if that tenant has not enabled the feed,
    preserve the full v18 server/rendered recovery path.
    """
    feed_jobs = paylocity(src)
    if feed_jobs or clean(src["Company"]).lower() in PUBLIC_BOARD_ENUMERATION:
        print(f"NRG Paylocity: parsed={len(feed_jobs)}")
        return feed_jobs
    return paylocity_v18(src)


def paylocity_v18(src):
    """Targeted Paylocity public-board crawler.

    Supports both All/{board-guid}/{company} boards and individual Details
    URLs. It enumerates only actual Paylocity detail pages and requires a
    recent explicit posting date before import.
    """
    starts = [src["URL"]]
    company = clean(src.get("Company", "")).lower()

    # Known current public board roots from the source inventory.
    known = {
        "dick broadcasting company": [
            "https://recruiting.paylocity.com/recruiting/jobs/All/da27c45a-0c7a-4cbe-a575-3444d884e49b/Dick-Broadcasting-Company-Inc",
        ],
        "nrg media": [
            "https://recruiting.paylocity.com/recruiting/jobs/All/76da5c58-0cdb-4886-86b6-41d72879e541/NRG-MEDIA-LLC",
        ],
        "weigel": [
            "https://recruiting.paylocity.com/recruiting/jobs/All/7cbe86ee-b534-47b4-9c82-d15e8b55a6cb/Weigel-Broadcasting-Co",
        ],
    }
    starts.extend(known.get(company, []))
    starts = list(dict.fromkeys(starts))

    queue = starts[:]
    seen_pages = set()
    details = set()

    while queue and len(seen_pages) < 160 and len(details) < 5000:
        page = queue.pop(0)
        if page.rstrip("/") in seen_pages:
            continue
        seen_pages.add(page.rstrip("/"))

        try:
            r = req("GET", page)
        except Exception:
            continue

        final = str(getattr(r, "url", "") or page)
        soup = BeautifulSoup(r.text, "html.parser")
        raw = html.unescape(r.text or "").replace("\\/", "/")

        def add(h):
            h = urljoin(final, h)
            hp = urlparse(h)
            if "recruiting.paylocity.com" not in hp.netloc.lower():
                return
            if re.search(r"/recruiting/jobs/details/\d+", hp.path, re.I):
                details.add(h.split("#", 1)[0])

        for a in soup.find_all("a", href=True):
            add(a["href"])
            h = urljoin(final, a["href"])
            hp = urlparse(h)
            if "recruiting.paylocity.com" not in hp.netloc.lower():
                continue
            label = clean(a.get_text(" ")).lower()
            if (
                re.search(r"\b(next|more|view more|load more)\b", label)
                or re.search(r"[?&](page|pageindex|start|offset)=\d+", h, re.I)
            ):
                if h.rstrip("/") not in seen_pages:
                    queue.append(h)

        for m in re.finditer(
            r'https?://recruiting\.paylocity\.com/[^"\'<>\s]*?/jobs/details/\d+[^"\'<>\s]*',
            raw,
            re.I,
        ):
            add(m.group(0).rstrip(".,);"))

        for m in re.finditer(r'["\']([^"\']*/Recruiting/Jobs/Details/\d+[^"\']*)["\']', raw, re.I):
            add(m.group(1))

    # If the source itself is a single detail page (Hope), include it.
    if re.search(r"/recruiting/jobs/details/\d+", src["URL"], re.I):
        details.add(src["URL"])

    out, seen_ids = [], set()
    for url in sorted(details):
        try:
            rr = req("GET", url)
            final = str(getattr(rr, "url", "") or url)
            j = _job_from_detail(src, final, rr.text)
            if not j:
                j = _direct_board_job(src, final, rr.text)
            if j and j.id not in seen_ids:
                seen_ids.add(j.id)
                out.append(j)
        except Exception:
            continue

    print(
        f"Paylocity server {src['Company']}: "
        f"listing_pages={len(seen_pages)} detail_urls={len(details)} parsed={len(out)}"
    )
    if out:
        return out
    return _paylocity_rendered_v18(src, starts)
def _ashby_board_name(url):
    p = urlparse(url)
    if "ashbyhq.com" not in p.netloc.lower():
        return ""
    parts = [unquote(x) for x in p.path.split("/") if x]
    return parts[0] if parts else ""


def ashby(src):
    """Native Ashby public job-board collector.

    Ashby exposes published jobs through a public posting API keyed by the
    board name. The collector uses canonical job URLs and still enforces the
    MJR posting window before emitting jobs.
    """
    board = _ashby_board_name(src["URL"])
    if not board:
        return []

    api = f"https://api.ashbyhq.com/posting-api/job-board/{quote(board)}"
    try:
        r = req("GET", api)
        payload = r.json()
    except Exception:
        return []

    rows = payload.get("jobs") if isinstance(payload, dict) else None
    if not isinstance(rows, list):
        return []

    out, seen_ids = [], set()

    for row in rows:
        if not isinstance(row, dict):
            continue

        # Ashby can expose publishedAt / publishedDate depending on API version.
        pd = None
        for key in ("publishedAt", "publishedDate", "createdAt", "updatedAt"):
            if row.get(key):
                pd = pdate(str(row.get(key)))
                if pd:
                    break
        if not pd or pd < CUTOFF:
            continue

        title = clean(row.get("title") or "")
        if not title:
            continue

        location = clean(
            row.get("location")
            or row.get("locationName")
            or row.get("workplaceLocation")
            or ""
        )

        desc_html = (
            row.get("descriptionHtml")
            or row.get("description")
            or row.get("descriptionPlain")
            or ""
        )
        desc = clean(BeautifulSoup(str(desc_html), "html.parser").get_text(" "))
        if len(desc) < 100:
            continue

        job_url = clean(
            row.get("jobUrl")
            or row.get("applyUrl")
            or row.get("url")
            or ""
        )
        if not job_url:
            jid0 = clean(row.get("id") or "")
            if jid0:
                job_url = f"https://jobs.ashbyhq.com/{quote(board)}/{quote(jid0)}"
        if not job_url:
            continue

        jid = clean(row.get("id") or "")
        if not jid:
            jid = hashlib.sha1(job_url.encode()).hexdigest()[:16]

        if jid in seen_ids:
            continue
        seen_ids.add(jid)

        combined = " ".join(
            clean(str(row.get(k) or ""))
            for k in ("title", "department", "team", "employmentType", "workplaceType")
        )

        out.append(
            Job(
                jid,
                title,
                src["Company"],
                desc,
                pd,
                jobtype(title, combined),
                category(title, desc, src["Industry"], src["Company"]),
                job_url,
                src["URL"],
                src["URL"],
                "",
                normalize_work_arrangement(
                    " ".join([desc, clean(str(row.get("workplaceType") or ""))]),
                    location,
                ),
                location,
                "",
                infer_country(location, src["Company"], desc),
            )
        )

    return out


RADIO_RECOVERY_COMPANIES = {
    "cumulus media", "educational media foundation", "bell media", "evanov",
    "lotus", "midwest communications", "pattison media", "rogers sports & media",
    "stingray", "townsquare media", "stephens media group", "pamal broadcasting",
}

def _radio_recovery_job(src, url, raw):
    j = _job_from_detail(src, url, raw)
    if j:
        return j
    soup = BeautifulSoup(raw, "html.parser")
    txt = clean(soup.get_text(" "))
    if len(txt) < 220:
        return None
    low = txt.lower()
    signals = ("apply","responsibilities","qualifications","requirements","employment",
               "full-time","part-time","position","resume","deadline","department","location")
    if sum(1 for x in signals if x in low) < 2:
        return None
    pd = _direct_board_date(raw)
    if pd and pd < CUTOFF:
        return None
    if not pd:
        # Never manufacture freshness for an undated evergreen radio page.
        # Source-specific collectors may use a persisted first-seen date only
        # when they can prove the URL is an actively enumerated job posting.
        return None
    headings = soup.find_all(["h1", "h2", "h3"])
    title = ""
    bad = {
        "careers",
        "jobs",
        "career opportunities",
        "job openings",
        "midwest careers",
        "stingray jobs",
        "open position at stingray",
    }

    # Prefer a real job-title heading. Stingray pages put "Stingray Jobs" first,
    # then "Open Position at Stingray", then the actual title.
    for node in headings:
        cand = clean(node.get_text(" "))
        cl = cand.lower()
        if not cand or cl in bad:
            continue
        if cl.startswith("job:"):
            cand = clean(cand[4:])
            cl = cand.lower()

        # Reject obvious section/branding headings.
        if cl in bad or cl.startswith("career opportunities"):
            continue

        if 4 <= len(cand) <= 180:
            # On individual Stingray /job/... pages the first remaining H1 is
            # the actual job title, even when it lacks one of our keyword hints.
            if "jobs.stingray.com/job/" in url.lower() and node.name == "h1":
                title = cand
                break

            if any(k in cl for k in (
                "producer","reporter","anchor","host","announcer","sales","account executive",
                "engineer","technician","director","manager","coordinator","assistant",
                "specialist","editor","personality","program","digital","marketing","promotions",
                "developer","analyst","auditor","partner","lead","executive","strategist",
                "operations","content","finance","hr","human resources"
            )):
                title = cand
                break
    if not title:
        return None
    # Lotus/OneCMS pages have a clean WordPress article body but substantial
    # navigation and footer content outside it.
    lotus_main = None
    if clean(src.get("Company", "")).lower() == "lotus":
        lotus_main = soup.select_one(".entry-content, .post-content, article .entry-content")
    main=(lotus_main or soup.find("main") or soup.find("article")
          or soup.find(attrs={"class":re.compile(r"(job.?description|job.?detail|posting|entry-content|career)",re.I)})
          or soup)
    desc=format_description(str(main))
    if len(strip_html(desc))<250:
        return None
    loc=""
    for pat in (
        r"(?:Job Location|Location)\s*:?\s*([A-Za-z0-9 .,'/\-&]+?)(?=\s+(?:Job Type|Employment Type|Category|Department|Posted|Apply|Deadline|$))",
        r"\b([A-Z][A-Za-z .'-]+,\s*[A-Z]{2})\b",
        r"\b([A-Z][A-Za-z .'-]+,\s*(?:ON|BC|AB|SK|MB|QC|NS|NB|NL|PE))\b",
    ):
        mm=re.search(pat,txt)
        if mm: loc=clean(mm.group(1)); break
    canonical=url.split("#",1)[0]
    jid=hashlib.sha1(canonical.encode()).hexdigest()[:16]
    return Job(jid,title,src["Company"],desc,pd,jobtype(title,txt),
               category(title,desc,src["Industry"],src["Company"]),canonical,
               src["URL"],src["URL"],"",normalize_work_arrangement(desc,loc or txt),
               loc,"",infer_country(loc or txt,src["Company"],desc))


def _radio_page_posted_date(raw):
    """Parse explicit posted dates used by direct radio-company career pages."""
    txt = clean(BeautifulSoup(raw, "html.parser").get_text(" "))
    patterns = (
        r"Posted\s+(?:Monday|Tuesday|Wednesday|Thursday|Friday|Saturday|Sunday)?\s*,?\s*"
        r"([A-Za-z]+\s+\d{1,2}(?:st|nd|rd|th)?\s*,\s*20\d{2})",
        r"(?:Posted|Date Posted|Posted Date)\s*:?\s*"
        r"([A-Za-z]+\s+\d{1,2}(?:st|nd|rd|th)?\s*,\s*20\d{2})",
    )
    for pat in patterns:
        m = re.search(pat, txt, re.I)
        if not m:
            continue
        value = re.sub(r"(\d{1,2})(?:st|nd|rd|th)", r"\1", m.group(1), flags=re.I)
        parsed = pdate(value)
        if parsed:
            return parsed
    return _direct_board_date(raw)


def _radio_direct_detail(src, url, raw, forced_title=""):
    """Build one direct-company radio job while requiring a real posted date."""
    soup = BeautifulSoup(raw, "html.parser")
    txt = clean(soup.get_text(" "))
    pd = _radio_page_posted_date(raw)
    if not pd or pd > TODAY or pd < feed_cutoff(jobtype(forced_title or txt[:180], txt)):
        return None

    h1 = soup.find("h1")
    h2 = soup.find("h2")
    title = clean(forced_title or (h1.get_text(" ") if h1 else "") or (h2.get_text(" ") if h2 else ""))
    if not title or title.lower() in {"careers", "careers list", "career opportunities", "jobs", "employment"}:
        return None

    main = (
        soup.select_one(".entry-content, .post-content, .career-content, .job-content")
        or soup.find("main") or soup.find("article") or soup
    )
    desc = format_description(str(main))
    if len(strip_html(desc)) < 220:
        return None

    loc = ""
    for pat in (
        r"(?:Work Location|Job Location|Location)\s*:?\s*([A-Za-z0-9 .,'/\-&]+?)(?=\s+(?:Job Type|Employment Type|Benefits|Schedule|How to Apply|Posted|$))",
        r"\b([A-Z][A-Za-z .'-]+,\s*[A-Z]{2})\b",
    ):
        m = re.search(pat, txt)
        if m:
            loc = clean(m.group(1))
            break

    canonical = url.split("#", 1)[0]
    jid = hashlib.sha1((src["Company"] + "|" + title + "|" + canonical).encode()).hexdigest()[:16]
    return Job(
        jid, title, src["Company"], desc, pd, jobtype(title, txt),
        category(title, desc, src["Industry"], src["Company"]), canonical,
        src["URL"], src["URL"], "", normalize_work_arrangement(desc, loc or txt),
        loc, "", infer_country(loc or txt, src["Company"], desc),
    )


def _radiofix_fast_get(url, timeout=4):
    """Single-attempt GET for distributed radio career sites.

    These employer-specific collectors must never use req(), whose nested retry
    policy is appropriate for primary ATS APIs but can turn a dead local radio
    site into a multi-minute stall.
    """
    try:
        r = SESSION.get(url, timeout=timeout, allow_redirects=True)
        if r.status_code >= 400:
            return None
        return r
    except requests.RequestException:
        return None


def renda_media_direct(src):
    """Enumerate Renda's current first-party career list without shared retries."""
    roots = [
        "https://rendabroadcasting.com/careers-list/",
        src.get("URL", ""),
    ]
    details = set()
    deadline = time.monotonic() + 20.0

    for root in list(dict.fromkeys(x for x in roots if x)):
        if time.monotonic() >= deadline:
            break
        r = _radiofix_fast_get(root, timeout=4)
        if not r:
            continue
        final = str(getattr(r, "url", "") or root)
        soup = BeautifulSoup(r.text, "html.parser")
        for a in soup.find_all("a", href=True):
            href = urljoin(final, a["href"]).split("#", 1)[0]
            host = urlparse(href).netloc.lower()
            path = urlparse(href).path.lower().rstrip("/")
            if host not in {"rendamedia.com", "www.rendamedia.com", "rendabroadcasting.com", "www.rendabroadcasting.com"}:
                continue
            if re.search(r"/careers-list/\d+$", path):
                details.add(href)
        for m in re.finditer(r'https?://(?:www\.)?(?:rendamedia|rendabroadcasting)\.com/careers-list/\d+', r.text, re.I):
            details.add(m.group(0).replace("\\/", "/"))
        for m in re.finditer(r'["\'](/careers-list/\d+)["\']', r.text, re.I):
            details.add(urljoin(final, m.group(1)))

    out, seen = [], set()
    for url in sorted(details)[:40]:
        if time.monotonic() >= deadline:
            break
        rr = _radiofix_fast_get(url, timeout=4)
        if not rr:
            continue
        try:
            final = str(getattr(rr, "url", "") or url)
            j = _radio_direct_detail(src, final, rr.text)
            if j and j.id not in seen:
                seen.add(j.id)
                out.append(j)
        except Exception:
            continue
    return out





def connoisseur_paycor(src):
    """Collect Connoisseur's first-party WP Job Openings inventory.

    Connoisseur's career-openings page uses the AWSM WP Job Openings plugin.
    Enumerate the rendered first-party job cards/details there; Paycor is only
    an application destination for some records, not the discovery source.
    """
    board = "https://connoisseurmedia.com/careers/"
    st = load_state()
    detail_urls = []
    paycor_rendered = {}
    paycor_meta = {}
    paycor_board_meta = {}
    def paycor_key(value):
        """Stable Paycor identity independent of source/lang query noise."""
        try:
            pu = urlparse(clean(str(value or "")))
            qu = parse_qs(pu.query)
            cid = clean((qu.get("clientId") or [""])[0])
            jid = clean((qu.get("id") or [""])[0])
            return (cid + "|" + jid) if jid else clean(str(value or "")).split("#", 1)[0]
        except Exception:
            return clean(str(value or "")).split("#", 1)[0]

    try:
        from playwright.sync_api import sync_playwright
        with sync_playwright() as p:
            browser = p.chromium.launch(headless=True)
            context = browser.new_context(
                user_agent=SESSION.headers.get(
                    "User-Agent",
                    "MJR-Jobs-Feed/1.0 (+https://www.mediajobsreport.com)",
                ),
                viewport={"width": 1440, "height": 1200},
            )
            page = context.new_page()

            # Capture the AWSM/WP Job Openings AJAX exchange. The public page
            # hydrates its inventory dynamically, so the request/response is
            # more authoritative than guessing at rendered anchors.
            awsm_requests = []
            awsm_responses = []
            def _cap_req(req):
                try:
                    if "admin-ajax.php" in (req.url or ""):
                        awsm_requests.append({
                            "url": req.url,
                            "method": req.method,
                            "post_data": req.post_data or "",
                        })
                except Exception:
                    pass
            def _cap_resp(resp):
                try:
                    if "admin-ajax.php" in (resp.url or ""):
                        body = resp.text()
                        awsm_responses.append({
                            "url": resp.url,
                            "status": resp.status,
                            "body": (body or "")[:12000],
                        })
                except Exception:
                    pass
            page.on("request", _cap_req)
            page.on("response", _cap_resp)

            embedded_hits = []
            def _embedded_response(resp):
                try:
                    u = resp.url or ""
                    if (
                        resp.request.resource_type in ("xhr", "fetch", "document")
                        and (
                            "recruitingbypaycor.com" in u.lower()
                            or "connoisseurmedia.com" in u.lower()
                        )
                    ):
                        body = ""
                        try:
                            body = resp.text()
                        except Exception:
                            pass
                        embedded_hits.append((
                            resp.request.method,
                            resp.status,
                            resp.request.resource_type,
                            u,
                            body[:8000],
                        ))
                except Exception:
                    pass
            page.on("response", _embedded_response)
            page.goto(board, wait_until="domcontentloaded", timeout=15000)
            page.wait_for_timeout(3500)
            print("Connoisseur embedded frames:", " | ".join(fr.url for fr in page.frames))
            try:
                controls = page.locator("a, button")
                limit = min(controls.count(), 80)
                for i in range(limit):
                    el = controls.nth(i)
                    txt = clean(el.inner_text() or "")
                    href = el.get_attribute("href") or ""
                    if re.search(r"(career|job|opening|position|view|search)", txt + " " + href, re.I):
                        print("CONNOISSEUR_CONTROL:", txt[:250], "|", href[:1000])
            except Exception as e:
                print("Connoisseur control scan error:", type(e).__name__, str(e)[:300])
            try:
                for fr in page.frames:
                    if "recruitingbypaycor.com" in (fr.url or "").lower():
                        print("CONNOISSEUR_PAYCOR_FRAME:", fr.url)
                        try:
                            print("CONNOISSEUR_PAYCOR_FRAME_TEXT:", clean(fr.locator("body").inner_text())[:10000])
                        except Exception:
                            pass
            except Exception:
                pass
            page.wait_for_timeout(1500)
            print(f"Connoisseur embedded network: responses={len(embedded_hits)}")
            for method, status, rtype, url, body in embedded_hits[:80]:
                if (
                    "recruitingbypaycor.com" in url.lower()
                    or re.search(r"(job|career|position|requisition|opening)", body[:6000], re.I)
                ):
                    print(
                        "CONNOISSEUR_EMBEDDED_NETWORK:",
                        method, "|", status, "|", rtype, "|", url,
                        "|", clean(body)[:6000]
                    )
            try:
                page.locator(".t-acceptAllButton").click(timeout=1000)
                page.wait_for_timeout(500)
            except Exception:
                pass
            try:
                page.evaluate("window.scrollTo(0, document.body.scrollHeight)")
                page.wait_for_timeout(1000)
            except Exception:
                pass

            hrefs = page.locator("a[href]").evaluate_all("(els) => els.map(a => a.href)")
            for h in hrefs:
                h = clean(str(h or "")).split("#", 1)[0]
                if not h:
                    continue
                hp = urlparse(h)
                host = hp.netloc.lower().replace("www.", "")
                path = hp.path.rstrip("/")
                if host == "connoisseurmedia.com" and (
                    re.search(r"/(?:job-openings|career-opportunity)/[^/]+$", path, re.I)
                    or re.search(r"/jobs?/[^/]+$", path, re.I)
                ):
                    detail_urls.append(h)

            # AWSM may keep the listing URL in card data attributes rather than
            # a conventional anchor. Capture those first-party values too.
            try:
                vals = page.locator("[class*='awsm-job'], [data-job-id], [data-id]").evaluate_all(
                    """els => els.flatMap(e => Array.from(e.attributes || [])
                        .map(a => a.value)
                        .filter(v => /connoisseurmedia\\.com\\/(?:job-openings|career-opportunity|job)\\//i.test(v)))"""
                )
                detail_urls.extend(clean(str(v or "")).split("#", 1)[0] for v in vals if v)
            except Exception:
                pass

            # Probe Paycor/Newton CareerV3 directly. Connoisseur's frame
            # source references /career/css/careerv3/newton.css, so enumerate
            # the sibling JS/resources and inspect them for the inventory
            # request used by Newton's public career UI.
            try:
                paycor_url = "https://recruitingbypaycor.com/career/iframe.action?clientId=8a7883d082ae53c80182f17d3aba194b"
                probe = context.new_page()
                probe.goto(paycor_url, wait_until="domcontentloaded", timeout=15000)
                probe.wait_for_timeout(2500)
                print("CONNOISSEUR_NEWTON_URL:", probe.url)
                resources = probe.locator("script[src], link[href]").evaluate_all(
                    """els => els.map(e => e.src || e.href || "").filter(Boolean)"""
                )
                for u in resources:
                    if re.search(r"(careerv3|newton|career|recruit)", u, re.I):
                        print("CONNOISSEUR_NEWTON_RESOURCE:", u[:3000])
                        if re.search(r"\\.js(?:\\?|$)", u, re.I):
                            try:
                                rr = probe.request.get(u, timeout=7000)
                                body = rr.text()
                                print("CONNOISSEUR_NEWTON_JS:", u[:1500], "|", clean(body)[:12000])
                            except Exception as ex:
                                print("CONNOISSEUR_NEWTON_JS_ERROR:", u[:1500], type(ex).__name__, str(ex)[:300])
                ph = probe.content()
                for pat in [
                    r"[^\\\"']*(?:Career|Job|Position|Requisition)[^\\\"']*\\.(?:action|json|do)[^\\\"']*",
                    r"/(?:career|Career)/[^\\\"'<> ]+",
                ]:
                    try:
                        for hit in re.findall(pat, ph, re.I)[:80]:
                            print("CONNOISSEUR_NEWTON_ENDPOINT_HINT:", clean(str(hit))[:3000])
                    except Exception:
                        pass
                probe.close()
            except Exception as e:
                print("Connoisseur Newton probe failed:", type(e).__name__, str(e)[:500])

            # Inspect the "View All Current Openings" handoff itself.
            # The landing page may launch Paycor through a form/script rather
            # than exposing its inventory as ordinary anchors.
            try:
                handoff = context.new_page()
                handoff.goto("https://connoisseurmedia.com/career-openings/", wait_until="domcontentloaded", timeout=15000)
                handoff.wait_for_timeout(2000)
                print("CONNOISSEUR_HANDOFF_URL:", handoff.url)
                for fr in handoff.frames:
                    print("CONNOISSEUR_HANDOFF_FRAME:", fr.url)
                    if "recruitingbypaycor.com" in (fr.url or "").lower():
                        try:
                            print("CONNOISSEUR_HANDOFF_PAYCOR_TEXT:", clean(fr.locator("body").inner_text())[:20000])
                        except Exception as ex:
                            print("CONNOISSEUR_HANDOFF_PAYCOR_TEXT_ERROR:", type(ex).__name__, str(ex)[:300])
                        try:
                            fres = fr.locator("script[src], link[href]").evaluate_all(
                                "els => els.map(e => e.src || e.href || '').filter(Boolean)"
                            )
                            for u in fres[:120]:
                                print("CONNOISSEUR_HANDOFF_PAYCOR_RESOURCE:", str(u)[:3000])
                        except Exception as ex:
                            print("CONNOISSEUR_HANDOFF_PAYCOR_RESOURCE_ERROR:", type(ex).__name__, str(ex)[:300])
                        try:
                            fh = fr.locator("a[href]").evaluate_all("""els => els.map(e => ({
                                text:(e.innerText || '').trim(),
                                href:e.href || '',
                                parent:(e.parentElement?.innerText || '').trim(),
                                grand:(e.parentElement?.parentElement?.innerText || '').trim()
                            }))""")
                            # Pair each job anchor with its containing Paycor
                            # listing card text so we retain the board's location.
                            try:
                                cards = fr.locator("a[href*='JobIntroduction.action']").evaluate_all("""els => els.map(a => ({
                                    href: a.href || '',
                                    text: (a.innerText || '').replace(/\s+/g,' ').trim(),
                                    card: ((a.closest('li, tr, article, [class*=job], [class*=position]') || a.parentElement || a).innerText || '').replace(/\s+/g,' ').trim()
                                }))""")
                                for card in cards:
                                    hu = clean(str(card.get("href") or "")).split("#",1)[0]
                                    if hu:
                                        # Normalize away source/lang noise so board metadata
                                        # matches the canonical detail URL used downstream.
                                        parsed_hu = urlparse(hu)
                                        q_hu = parse_qs(parsed_hu.query)
                                        cid_hu = (q_hu.get("clientId") or [""])[0]
                                        jid_hu = (q_hu.get("id") or [""])[0]
                                        meta_key = cid_hu + "|" + jid_hu if jid_hu else hu
                                        paycor_board_meta[meta_key] = {
                                            "title": clean(str(card.get("text") or "")),
                                            "card": clean(str(card.get("card") or "")),
                                        }
                            except Exception:
                                pass
                            paycor_found = 0
                            for item in fh[:300]:
                                href = clean(str(item.get("href") or "")).split("#", 1)[0]
                                if re.search(r"/career/JobIntroduction\.action\?", href, re.I):
                                    detail_urls.append(href)
                                    title_text = clean(str(item.get("text") or ""))
                                    ph = urlparse(href)
                                    qh = parse_qs(ph.query)
                                    cid = (qh.get("clientId") or [""])[0]
                                    jid = (qh.get("id") or [""])[0]
                                    mk = cid + "|" + jid if jid else href
                                    existing = paycor_board_meta.get(mk) or {}
                                    # Paycor often puts the clickable target on an
                                    # empty/icon anchor while the title and address
                                    # live in its parent container. Preserve that
                                    # nearby listing text with the job ID itself.
                                    nearby = str(item.get("parent") or "")
                                    grand = str(item.get("grand") or "")
                                    context_text = nearby if len(clean(nearby)) >= len(clean(title_text)) + 3 else grand
                                    lines = [
                                        clean(x) for x in re.split(r"[\\r\\n]+", context_text)
                                        if clean(x)
                                    ]
                                    if not title_text:
                                        for line in lines:
                                            if (
                                                len(line) <= 180
                                                and not re.search(r"^(?:apply|view|details|career openings?)$", line, re.I)
                                                and not re.match(r"^\d{1,6}\s+", line)
                                            ):
                                                title_text = line
                                                break
                                    existing["title"] = title_text or existing.get("title", "")
                                    existing["card"] = clean(context_text) or existing.get("card", "")
                                    existing["card_lines"] = lines
                                    paycor_board_meta[mk] = existing
                                    paycor_found += 1
                                print("CONNOISSEUR_HANDOFF_PAYCOR_LINK:", clean(str(item))[:4000])
                            print("CONNOISSEUR_PAYCOR_ENUMERATED:", paycor_found)
                            for _mk, _mv in list(paycor_board_meta.items())[:3]:
                                print("CONNOISSEUR_PAYCOR_BOARD_META:", _mk, "|", clean(str(_mv))[:1800])

                            # Paycor occasionally returns a blank CareerHome iframe.
                            # Retry the first-party board directly before accepting zero.
                            if paycor_found == 0:
                                retry_url = "https://recruitingbypaycor.com/career/CareerHome.action?clientId=8a7883d082ae53c80182f17d3aba194b"
                                for _attempt in range(2):
                                    try:
                                        rp = context.new_page()
                                        rp.goto(retry_url, wait_until="domcontentloaded", timeout=20000)
                                        rp.wait_for_timeout(2500)
                                        retry_links = rp.locator("a[href*='JobIntroduction.action']").evaluate_all(
                                            "els => els.map(a => ({href:a.href||'', text:(a.innerText||'').trim(), card:((a.parentElement?.parentElement?.innerText||a.parentElement?.innerText||'')).replace(/\s+/g,' ').trim()}))"
                                        )
                                        rp.close()
                                        for item in retry_links:
                                            hu = clean(str(item.get("href") or "")).split("#", 1)[0]
                                            if not hu:
                                                continue
                                            detail_urls.append(hu)
                                            ph = urlparse(hu)
                                            qh = parse_qs(ph.query)
                                            cid = (qh.get("clientId") or [""])[0]
                                            jid = (qh.get("id") or [""])[0]
                                            mk = cid + "|" + jid if jid else hu
                                            paycor_board_meta[mk] = {
                                                "title": clean(str(item.get("text") or "")),
                                                "card": clean(str(item.get("card") or "")),
                                            }
                                        paycor_found = len(retry_links)
                                        print("CONNOISSEUR_PAYCOR_RETRY_ENUMERATED:", paycor_found)
                                        if paycor_found:
                                            break
                                    except Exception as ex:
                                        print("CONNOISSEUR_PAYCOR_RETRY_ERROR:", type(ex).__name__, str(ex)[:200])

                            # Render Paycor detail pages in the authenticated/live
                            # browser context. Standalone HTTP requests to these
                            # JobIntroduction pages do not expose parseable content.
                            paycor_urls = list(dict.fromkeys(
                                u for u in detail_urls
                                if "recruitingbypaycor.com/career/JobIntroduction.action" in u
                            ))
                            detail_page = context.new_page()
                            detail_page.set_default_timeout(8000)
                            for n, job_url in enumerate(paycor_urls[:300], 1):
                                try:
                                    detail_page.goto(job_url, wait_until="domcontentloaded", timeout=9000)
                                    detail_page.wait_for_timeout(350)
                                    rendered_html = detail_page.content()
                                    rendered_text = clean(detail_page.locator("body").inner_text())
                                    # Paycor occasionally returns Connoisseur's generic
                                    # wrapper instead of the requested posting. Do not retry
                                    # every bad detail here: skip it for this crawl and let
                                    # normal state/retention preserve previously seen jobs.
                                    wrapper_marker = "Connoisseur Media is an equal-opportunity employer"
                                    # The Connoisseur wrapper is generic; the actual
                                    # Paycor job description lives inside its iframe.
                                    for _job_frame in detail_page.frames:
                                        if "recruitingbypaycor.com" not in (_job_frame.url or "").lower():
                                            continue
                                        try:
                                            _frame_text = clean(_job_frame.locator("body").inner_text())
                                            _frame_html = _job_frame.locator("body").inner_html()
                                            if len(_frame_text) >= 200:
                                                rendered_text = _frame_text
                                                rendered_html = "<html><body>" + _frame_html + "</body></html>"
                                                break
                                        except Exception:
                                            pass
                                    if n == 1:
                                        print("CONNOISSEUR_PAYCOR_DETAIL_URL:", detail_page.url)
                                        print("CONNOISSEUR_PAYCOR_DETAIL_TEXT:", rendered_text[:12000])
                                        for _fr in detail_page.frames:
                                            print("CONNOISSEUR_PAYCOR_DETAIL_FRAME:", _fr.url)
                                            try:
                                                _ft = clean(_fr.locator("body").inner_text())
                                                if _ft and _ft != rendered_text:
                                                    print("CONNOISSEUR_PAYCOR_DETAIL_FRAME_TEXT:", _ft[:12000])
                                            except Exception:
                                                pass
                                        try:
                                            _detail_links = detail_page.locator("a[href]").evaluate_all(
                                                "els => els.map(a => ({text:(a.innerText||'').trim(), href:a.href||''})).filter(x => /job|description|position|apply|career/i.test(x.text+' '+x.href))"
                                            )
                                            print("CONNOISSEUR_PAYCOR_DETAIL_LINKS:", clean(str(_detail_links))[:12000])
                                        except Exception:
                                            pass
                                    if wrapper_marker in rendered_text and "Skip to content" in rendered_text:
                                        print("CONNOISSEUR_PAYCOR_WRAPPER_SKIPPED:", n, job_url[:500])
                                        continue
                                    pj = urlparse(job_url)
                                    qj = parse_qs(pj.query)
                                    render_key = ((qj.get("clientId") or [""])[0] + "|" + (qj.get("id") or [""])[0])
                                    bm = paycor_board_meta.get(render_key) or paycor_board_meta.get(job_url) or {}
                                    paycor_rendered[render_key] = (
                                        rendered_html,
                                        rendered_text,
                                        clean(str(bm.get("title") or "")),
                                        clean(str(bm.get("card") or "")),
                                    )
                                    try:
                                        meta = detail_page.locator("body").evaluate("""body => {
                                            const norm = s => (s || '').replace(/\s+/g,' ').trim();
                                            const headings = Array.from(body.querySelectorAll('h1,h2,h3,.job-title,.position-title,[class*=title]'))
                                                .map(e => norm(e.innerText)).filter(Boolean);
                                            const title = headings.find(x => !/career openings|connoisseur media|job description|apply/i.test(x)) || '';
                                            const text = norm(body.innerText);
                                            const loc = text.match(/(?:Location|Job Location)\s*:?\s*([^\\n]{2,180})/i);
                                            return {title, location: loc ? norm(loc[1]) : ''};
                                        }""")
                                        if meta:
                                            paycor_meta[render_key] = meta
                                    except Exception:
                                        pass
                                except Exception as ex:
                                    print("CONNOISSEUR_PAYCOR_DETAIL_ERROR:", n, job_url[:500], type(ex).__name__, str(ex)[:300])
                            detail_page.close()
                            print("CONNOISSEUR_PAYCOR_RENDERED:", len(paycor_rendered))
                        except Exception as ex:
                            print("CONNOISSEUR_HANDOFF_PAYCOR_LINK_ERROR:", type(ex).__name__, str(ex)[:300])
                forms = handoff.locator("form").evaluate_all("""els => els.map(f => ({
                    action: f.action || "",
                    method: f.method || "",
                    text: (f.innerText || "").slice(0,1000),
                    html: f.outerHTML.slice(0,4000)
                }))""")
                for item in forms[:30]:
                    print("CONNOISSEUR_HANDOFF_FORM:", clean(str(item))[:5000])
                scripts = handoff.locator("script").evaluate_all(
                    "els => els.map(s => (s.src || '') + ' ' + (s.textContent || '')).filter(x => /paycor|recruit|clientId|careerhome|opening/i.test(x))"
                )
                for item in scripts[:30]:
                    print("CONNOISSEUR_HANDOFF_SCRIPT:", clean(str(item))[:8000])
                html = handoff.content()
                for m in re.findall(r"https?://[^\\\"'<> ]+", html, re.I):
                    if re.search(r"(paycor|recruit|career|job|opening)", m, re.I):
                        print("CONNOISSEUR_HANDOFF_LINK:", m[:3000])
                handoff.close()
            except Exception as e:
                print("Connoisseur handoff diagnostic failed:", type(e).__name__, str(e)[:500])

            print(f"Connoisseur AWSM board: hrefs={len(hrefs)} details={len(detail_urls)}")
            print(f"Connoisseur AWSM AJAX: requests={len(awsm_requests)} responses={len(awsm_responses)}")
            for item in awsm_requests[:20]:
                pdata = clean(str(item.get("post_data") or ""))
                print(
                    "CONNOISSEUR_AWSM_REQUEST:",
                    item.get("method"), "|", item.get("url"), "|", pdata[:4000]
                )
            for item in awsm_responses[:20]:
                body = clean(str(item.get("body") or ""))
                print(
                    "CONNOISSEUR_AWSM_RESPONSE:",
                    item.get("status"), "|", item.get("url"), "|", body[:8000]
                )
            browser.close()
    except Exception as e:
        print(f"Connoisseur AWSM render failed: {e}")

    detail_urls = list(dict.fromkeys(detail_urls))
    out = []
    for url in detail_urls[:300]:
        key = url.rstrip("/").lower()
        stable_paycor_key = paycor_key(url)
        rendered = paycor_rendered.get(stable_paycor_key) or paycor_rendered.get(url)
        if rendered:
            raw_html, txt, rendered_title, rendered_card = rendered
            class _RenderedResponse:
                text = raw_html
            r = _RenderedResponse()
        else:
            try:
                r = _req_raw("GET", url, timeout=4, tries=1)
            except Exception:
                continue
            raw_html = r.text
            txt = clean(BeautifulSoup(raw_html, "html.parser").get_text(" "))
        soup = BeautifulSoup(raw_html, "html.parser")
        stable_paycor_key = paycor_key(url)
        board_meta_direct = paycor_board_meta.get(stable_paycor_key) or {}
        direct_title = clean(str(board_meta_direct.get("title") or rendered_title or "")) if rendered else clean(str(board_meta_direct.get("title") or ""))
        direct_card = clean(str(board_meta_direct.get("card") or rendered_card or "")) if rendered else clean(str(board_meta_direct.get("card") or ""))

        # Paycor iframe pages do not expose the structured title/date fields
        # expected by the generic detail parser. When we have the authoritative
        # board record plus the real iframe body, construct the job directly.
        if rendered and direct_title and txt and len(txt) >= 200:
            loc_matches = re.findall(
                r"([A-Z][A-Za-z .'-]{1,80}),[ ]*([A-Z]{2})(?:[ ]+[0-9]{5}(?:-[0-9]{4})?)?",
                direct_card,
            )
            city, state = "", ""
            if loc_matches:
                city, state = loc_matches[-1]
                city = clean(city.split(",")[-1])
                state = state.upper()

            pd = _direct_board_date(txt)
            if not pd:
                # Paycor does not consistently publish a posting date. Preserve
                # the first-seen date by stable Paycor job identity rather than
                # assigning TODAY on every crawl. Global state is URL-keyed, so
                # locate the prior record by the deterministic Job.id generated
                # from clientId|Paycor job id.
                stable_job_id = hashlib.sha1(stable_paycor_key.encode()).hexdigest()[:16]
                stored = {}
                for _state_row in st.values():
                    if not isinstance(_state_row, dict):
                        continue
                    _stored_job = _state_row.get("job") or {}
                    if isinstance(_stored_job, dict) and clean(str(_stored_job.get("id") or "")) == stable_job_id:
                        stored = _stored_job
                        break
                try:
                    pd = date.fromisoformat(str(stored.get("date") or ""))
                except Exception:
                    # First production sighting only: establish the first-seen
                    # date. Subsequent crawls recover this value by Paycor ID.
                    pd = TODAY
            jt = jobtype(direct_title, txt)
            cat = category(direct_title, txt, src["Industry"], src["Company"])
            _ct = direct_title.lower()
            if "intern" in _ct:
                cat = "Internships"
            elif any(x in _ct for x in ("account executive", "account manager", "sales executive", "sales director", "sales manager", "marketing consultant", "digital sales")):
                cat = "Sales & Marketing"
            elif any(x in _ct for x in ("network administrator", "chief engineer", "remote technician")):
                cat = "Engineering"
            elif "traffic coordinator" in _ct or "sales assistant" in _ct or "administrative" in _ct:
                cat = "Business Office"
            elif any(x in _ct for x in ("on-air", "on air", "board operator", "program director", "news reporter", "street team", "promotions")):
                cat = "Radio"

            # Keep only the actual iframe posting text. Paycor's body HTML
            # also contains application-form controls that polluted the feed.
            desc_html = "<p>" + (
                txt.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
            ) + "</p>"
            out.append(Job(
                hashlib.sha1(stable_paycor_key.encode()).hexdigest()[:16],
                direct_title, src["Company"], desc_html, pd, jt, cat,
                url, src["URL"], src["URL"], "",
                normalize_work_arrangement(txt, (city + ", " + state).strip(", ")),
                city, state, "US",
            ))
            continue

        j = _job_from_detail(src, url, raw_html)
        if j:
            if rendered:
                meta = paycor_meta.get(stable_paycor_key) or paycor_meta.get(url) or {}
                pu = urlparse(url)
                qu = parse_qs(pu.query)
                meta_key = ((qu.get("clientId") or [""])[0] + "|" + (qu.get("id") or [""])[0])
                board_meta = paycor_board_meta.get(stable_paycor_key) or paycor_board_meta.get(meta_key) or paycor_board_meta.get(url) or {}
                real_title = clean(str(rendered_title or board_meta.get("title") or meta.get("title") or ""))
                # The Paycor iframe now supplies the true description,
                # while the live board remains the authoritative title source.
                if real_title:
                    j.title = real_title
                    j.jobtype = jobtype(j.title, txt)
                    j.category = category(j.title, txt, src["Industry"], src["Company"])
                    _ct = j.title.lower()
                    if "intern" in _ct:
                        j.category = "Internships"
                    elif any(x in _ct for x in ("account executive", "account manager", "sales executive", "sales director", "sales manager", "marketing consultant", "digital sales")):
                        j.category = "Sales & Marketing"
                    elif any(x in _ct for x in ("network administrator", "chief engineer", "remote technician")):
                        j.category = "Engineering"
                    elif "traffic coordinator" in _ct or "sales assistant" in _ct or "administrative" in _ct:
                        j.category = "Business Office"
                    elif any(x in _ct for x in ("on-air", "on air", "board operator", "program director", "news reporter", "street team", "promotions")):
                        j.category = "Radio"

                # The live Paycor listing carries the physical address even when
                # JobIntroduction renders a generic shell. Bind city/state from
                # that same job-ID record instead of leaving Google Jobs location
                # fields blank.
                card_lines = board_meta.get("card_lines") or []
                card_text = " | ".join(card_lines) or clean(str(rendered_card or board_meta.get("card") or ""))
                loc_matches = re.findall(
                    r"\\b([A-Z][A-Za-z .'-]{1,80}),\s*([A-Z]{2})(?:\s+\d{5}(?:-\d{4})?)?\\b",
                    card_text,
                )
                if loc_matches:
                    loc_city, loc_state = loc_matches[-1]
                    # Address text can precede the final city; keep only the
                    # final comma-delimited place component.
                    j.city = clean(loc_city.split(",")[-1])
                    j.state = loc_state.upper()
                    j.country = "US"
                    j.work_arrangement = normalize_work_arrangement(
                        txt, j.city + ", " + j.state
                    )

                # Fall back to the board anchor text if Paycor omits a usable H1.
                if j.title.lower() in ("career openings", "careers", "job openings"):
                    try:
                        anchor_title = next(
                            clean(str(x.get("text") or "")) for x in fh
                            if clean(str(x.get("href") or "")).split("#",1)[0] == url
                        )
                        if anchor_title:
                            j.title = anchor_title
                    except Exception:
                        pass
            # Connoisseur is radio-first for programming/on-air/promotions.
            probe = (j.title + " " + strip_html(j.description)[:1200])
            if re.search(r"\\b(program|on[- ]?air|air talent|host|promotion|content director|producer|board operator)\\b", probe, re.I):
                if not re.search(r"\\b(sales|account executive|market manager|general manager)\\b", j.title, re.I):
                    j.category = "Radio"
            if job_is_fresh(j):
                out.append(j)
            continue

        h1 = soup.find("h1")
        title = clean(h1.get_text(" ") if h1 else "")
        if not title:
            continue
        main = (
            soup.find(attrs={"class": re.compile(r"(awsm-job-content|job-content|entry-content)", re.I)})
            or soup.find("main") or soup.find("article") or soup
        )
        desc = format_description(str(main))
        plain = clean(main.get_text(" "))
        if len(strip_html(desc)) < 120:
            continue

        pd = _direct_board_date(r.text)
        if not pd:
            stored = st.get(key, {}).get("job", {}) if isinstance(st.get(key), dict) else {}
            try:
                pd = date.fromisoformat(str(stored.get("date") or ""))
            except Exception:
                pd = TODAY

        jt = jobtype(title, txt)
        if not job_is_fresh(Job("", title, src["Company"], desc, pd, jt, "", url,
                                board, board, "", "", "", "", "")):
            continue

        city = state = ""
        m = re.search(r"(?:Location|Job Location)\s*:?\s*([A-Z][A-Za-z .'-]+),\s*([A-Z]{2})\\b", txt, re.I)
        if m:
            city, state = clean(m.group(1)), m.group(2).upper()

        cat = category(title, plain, src["Industry"], src["Company"])
        if re.search(r"\\b(program|on[- ]?air|air talent|host|promotion|content director|producer|board operator)\\b", title + " " + plain[:1200], re.I):
            if not re.search(r"\\b(sales|account executive|market manager|general manager)\\b", title, re.I):
                cat = "Radio"

        apply_url = url
        for a in soup.find_all("a", href=True):
            label = clean(a.get_text(" "))
            h = urljoin(url, a["href"])
            if re.search(r"\\b(apply|application)\\b", label, re.I) and h.startswith("http"):
                apply_url = h
                break

        out.append(Job(
            hashlib.sha1(key.encode()).hexdigest()[:16], title, src["Company"],
            desc, pd, jt, cat, apply_url, url, board, "",
            normalize_work_arrangement(txt, (city + (", " + state if state else ""))),
            city, state, infer_country((city + " " + state), src["Company"], plain),
        ))

    print(f"Connoisseur AWSM active board: enumerated={len(detail_urls)} parsed={len(out)}")
    return out


def connoisseur_direct(src):
    """Collect Connoisseur's authoritative active career-opportunity pages."""
    roots = [
        "https://connoisseurmedia.com/careers/",
        "https://connoisseurmedia.com/career-opportunity/",
    ]
    st = load_state()
    detail_urls = []
    for root in roots:
        try:
            r = _req_raw("GET", root, timeout=5, tries=1)
        except Exception:
            continue
        soup = BeautifulSoup(r.text, "html.parser")
        for a in soup.find_all("a", href=True):
            h = urljoin(str(getattr(r, "url", "") or root), a["href"]).split("#", 1)[0]
            if re.search(r"connoisseurmedia\.com/career-opportunity/[^/?#]+/?$", h, re.I):
                detail_urls.append(h)
    detail_urls = list(dict.fromkeys(detail_urls))

    # The current Connoisseur careers inventory is hydrated client-side.
    # If the server HTML exposes no detail links, render only the authoritative
    # careers page and harvest first-party /career-opportunity/ URLs.
    if not detail_urls:
        try:
            from playwright.sync_api import sync_playwright
            with sync_playwright() as p:
                browser = p.chromium.launch(headless=True)
                page = browser.new_page()
                page.goto("https://connoisseurmedia.com/careers/", wait_until="domcontentloaded", timeout=15000)
                try:
                    page.wait_for_timeout(2500)
                except Exception:
                    pass
                # One bounded scroll is enough to trigger lazy-loaded cards.
                try:
                    page.evaluate("window.scrollTo(0, document.body.scrollHeight)")
                    page.wait_for_timeout(1200)
                except Exception:
                    pass
                hrefs = page.locator("a[href]").evaluate_all(
                    "(els) => els.map(a => a.href)"
                )
                # Paycor's hosted widget can live in an iframe. Capture its
                # actual recruitingbypaycor.com source and links rather than
                # guessing a tenant/client ID.
                frame_urls = [fr.url for fr in page.frames if fr.url]
                paycor_frames = [
                    u for u in frame_urls
                    if "recruitingbypaycor.com" in u.lower()
                ]
                for fr in page.frames:
                    if "recruitingbypaycor.com" not in (fr.url or "").lower():
                        continue
                    try:
                        hrefs.extend(fr.locator("a[href]").evaluate_all(
                            "(els) => els.map(a => a.href)"
                        ))
                    except Exception:
                        pass
                print("CONNOISSEUR_PAYCOR_FRAMES:", " | ".join(paycor_frames))
                for h in hrefs:
                    h = clean(str(h or "")).split("#", 1)[0]
                    if (
                        "recruitingbypaycor.com" in h.lower()
                        and re.search(r"(?:JobIntroduction\\.action|[?&](?:id|jobId)=)", h, re.I)
                    ) or (
                        "connoisseurmedia.com/career-openings/" in h.lower()
                        and re.search(r"[?&]gnk=job(?:&|$)", h, re.I)
                        and re.search(r"[?&]gni=", h, re.I)
                    ):
                        detail_urls.append(h)
                print(
                    f"Connoisseur rendered board: status={page.url} "
                    f"hrefs={len(hrefs)} details={len(detail_urls)}"
                )
                if not detail_urls:
                    for _h in hrefs[:80]:
                        print("CONNOISSEUR_HREF:", clean(str(_h or "")))
                browser.close()
        except Exception as e:
            print(f"Connoisseur rendered board failed: {e}")

    detail_urls = list(dict.fromkeys(detail_urls))
    out = []
    for url in detail_urls[:250]:
        key = url.rstrip("/").lower()
        try:
            r = _req_raw("GET", url, timeout=5, tries=1)
        except Exception:
            continue
        soup = BeautifulSoup(r.text, "html.parser")
        txt = clean(soup.get_text(" "))
        h1 = soup.find("h1")
        title = clean(h1.get_text(" ") if h1 else "")
        if not title:
            continue

        # Description ends before the application form where possible.
        main = soup.find("main") or soup.find("article") or soup
        for form in main.find_all("form"):
            form.decompose()
        desc = format_description(str(main))
        plain = clean(main.get_text(" "))
        if len(strip_html(desc)) < 200:
            continue

        pd = _direct_board_date(r.text)
        if not pd:
            stored = st.get(key, {}).get("job", {}) if isinstance(st.get(key), dict) else {}
            try:
                pd = date.fromisoformat(str(stored.get("date") or ""))
            except Exception:
                pd = TODAY

        jt = jobtype(title, txt)
        probe = Job("", title, src["Company"], desc, pd, jt, "", url,
                    src["URL"], src["URL"], "", "", "", "")
        if not job_is_fresh(probe):
            continue

        city = state = ""
        country = "US"
        m = re.search(r"(?:Location\s*:?\s*)?([A-Z][A-Za-z .'-]+),\s*([A-Z]{2})\b", txt)
        if m:
            city, state = clean(m.group(1)), m.group(2)
        elif re.search(r"\bVarious Markets Nationwide\b", txt, re.I):
            city = "Various Markets Nationwide"

        cat = category(title, plain, src["Industry"], src["Company"])
        # Connoisseur is radio-first; programming/on-air/promotions/content
        # openings belong in Radio unless a more specific business function
        # (Management/Sales/etc.) is explicit.
        if re.search(r"\b(program|on[- ]?air|air talent|host|promotion|content director)\b", title + " " + plain[:1200], re.I):
            if not re.search(r"\b(sales|market manager|general manager)\b", title, re.I):
                cat = "Radio"

        out.append(Job(
            hashlib.sha1(key.encode()).hexdigest()[:16],
            title, src["Company"], desc, pd, jt, cat, url,
            src["URL"], src["URL"], "",
            normalize_work_arrangement(txt, (city + (", " + state if state else ""))),
            city, state, country,
        ))
    print(f"Connoisseur active board: enumerated={len(detail_urls)} parsed={len(out)}")
    return out


def midwest_family_direct(src):
    """Collect Mid-West Family openings from verified local market career pages."""
    markets = [
        ("Madison, WI", "https://www.midwestfamilymadison.com/careers/"),
        ("La Crosse, WI", "https://midwestfamilylacrosse.com/careers/"),
        ("Southwest, MI", "https://www.midwestfamilyswmi.com/careers/"),
        ("Springfield, MO", "https://www.mwfmarketing.fm/category/careers/"),
        ("Eau Claire, WI", "https://www.midwestfamilyeauclaire.com/careers/"),
        ("Rockford, IL", "https://midwestfamilynorthernillinois.com/careers/"),
        ("South Bend, IN", "https://www.midwestfamilysouthbend.com/careers/"),
    ]
    st = load_state()
    out, seen = [], set()

    def stable_date(key, explicit=None):
        if explicit:
            return explicit
        stored = st.get(key, {}).get("job", {}) if isinstance(st.get(key), dict) else {}
        try:
            return date.fromisoformat(str(stored.get("date") or ""))
        except Exception:
            return TODAY

    skip_titles = {
        "careers", "open positions", "explore opportunities", "contact us",
        "company", "services", "why join us", "our mission & vision",
        "job responsibilities", "responsibilities", "requirements",
        "qualifications", "benefits", "salary and benefits", "contact",
        "position details", "description", "job description",
        "about us", "bonus skills", "eeo statement", "experience",
        "pay range", "personal requirements", "salary",
        "we’re looking for", "we're looking for", "what you need",
        "what you’ll do", "what you'll do", "what’s in it for you",
        "what's in it for you", "why this role", "work schedule",
        "hard skills", "additional qualifications"
    }

    for market, page in markets:
        try:
            r = _req_raw("GET", page)
        except Exception as ex:
            print("MIDWEST_FAMILY_PAGE_ERROR:", market, type(ex).__name__, str(ex)[:200])
            continue

        final = str(getattr(r, "url", "") or page)
        soup = BeautifulSoup(r.text, "html.parser")
        candidates = []

        # First collect obvious job/card containers. Modern market sites wrap
        # each opening in article/entry/post/card blocks rather than placing all
        # description text as direct siblings of the title heading.
        for box in soup.select("article, .post, .entry, .job, .career, [class*='job-'], [class*='career-'], [class*='post-']"):
            txt = clean(box.get_text(" "))
            if len(txt) < 120 or not any(term in txt.lower() for term in (
                "apply", "resume", "employment", "full-time", "full time",
                "part-time", "part time", "responsibilit", "qualification",
                "salary", "compensation", "position",
            )):
                continue
            head = box.find(["h1","h2","h3","h4","h5"])
            title = clean(head.get_text(" ") if head else "")
            if not title or title.lower().rstrip(":") in skip_titles:
                # An apply/details anchor often carries the role when the card
                # has no useful heading.
                for a in box.find_all("a", href=True):
                    label = clean(a.get_text(" "))
                    if label and len(label) < 180 and not re.match(r"^(apply|learn more|details|read more)$", label, re.I):
                        title = label
                        break
            if title and title.lower().rstrip(":") not in skip_titles:
                candidates.append((title, box))

        # Fallback: use headings but climb to the nearest substantial parent
        # instead of relying on direct next_siblings.
        for head in soup.find_all(["h1","h2","h3","h4","h5"]):
            title = clean(head.get_text(" "))
            if not title or title.lower().rstrip(":") in skip_titles:
                continue
            box = head
            for _ in range(5):
                parent = getattr(box, "parent", None)
                if not parent:
                    break
                ptxt = clean(parent.get_text(" "))
                if 150 <= len(ptxt) <= 12000:
                    box = parent
                    if any(term in ptxt.lower() for term in (
                        "apply", "resume", "employment", "responsibilit",
                        "qualification", "salary", "position",
                    )):
                        break
                else:
                    break
            candidates.append((title, box))

        print("MIDWEST_FAMILY_CANDIDATES:", market, len(candidates))

        for title, box in candidates:
            title_key = title.lower().strip().rstrip(":")
            if title_key == "join the ownership class." and "account-executive" in str(box).lower():
                title = "Account Executive"
                title_key = "account executive"
            if (
                "@" in title
                or title_key in skip_titles
                or title_key.startswith("what’s in it for you")
                or title_key.startswith("what's in it for you")
            ):
                continue
            raw = str(box)
            body = clean(box.get_text(" "))
            if len(body) < 120:
                continue
            if not any(term in body.lower() for term in (
                "apply", "resume", "employment", "full-time", "full time",
                "part-time", "part time", "responsibilit", "qualification",
                "salary", "compensation", "position",
            )):
                continue

            apply_url = final
            for a in box.find_all("a", href=True):
                h = urljoin(final, a["href"]).split("#", 1)[0]
                label = clean(a.get_text(" ")).lower()
                if not h.startswith("http") or h.rstrip("/") == final.rstrip("/"):
                    continue
                if (
                    re.search(r"/(?:job|jobs|career|careers|apply|employment)/", h, re.I)
                    or h.lower().endswith(".pdf")
                    or any(term in label for term in ("apply", "job description", "details", "learn more"))
                ):
                    apply_url = h
                    break

            key = apply_url.rstrip("/").lower()
            if key == final.rstrip("/").lower():
                key += "#" + re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")
                apply_url = key
            if key in seen:
                continue

            pd = _direct_board_date(raw) or _direct_board_date(body[:2500])
            pd = stable_date(key, pd)
            jt = jobtype(title, body)
            probe = Job("", title, src["Company"], body, pd, jt, "", apply_url,
                        src["URL"], src["URL"], "", "", "", "")
            if not job_is_fresh(probe):
                continue

            locm = re.search(r"([A-Z][A-Za-z .'-]+),[ ]*([A-Z]{2})", body)
            market_match = re.match(r"(.+?),[ ]*([A-Z]{2})$", market)
            if locm:
                city, state = clean(locm.group(1)), locm.group(2)
            elif market_match:
                city, state = clean(market_match.group(1)), market_match.group(2)
            else:
                city, state = market, ""
            loc = (city + ", " + state).strip(", ")


            seen.add(key)
            cat = category(title, body, src["Industry"], src["Company"])
            # Mid-West Family is radio-first for programming/on-air/promotions.
            if any(term in (title + " " + body[:1200]).lower() for term in (
                "program director", "on-air", "on air", "air personality",
                "promotions", "producer", "board operator", "morning show",
            )):
                if not any(term in title.lower() for term in ("sales", "account executive", "marketing")):
                    cat = "Radio"

            desc = format_description(raw)
            if len(desc) > 12000:
                desc = "<p>" + body[:10000].replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;") + "</p>"

            out.append(Job(
                hashlib.sha1(key.encode()).hexdigest()[:16], title, src["Company"],
                desc, pd, jt, cat,
                apply_url, src["URL"], src["URL"], "",
                normalize_work_arrangement(body, loc), city, state, "US",
            ))

    print("MIDWEST_FAMILY_PARSED:", len(out))
    return out




def mbs_radio_jobs(src):
    """Collect current MBS Radio openings from its first-party career cards."""
    url = src["URL"]
    try:
        response = req("GET", url)
    except Exception as exc:
        print(f"MBS careers request failed: {type(exc).__name__}")
        return []
    soup = BeautifulSoup(response.text, "html.parser")
    out, seen = [], set()
    for card in soup.select("section.career"):
        title_node = card.find(["h4", "h3"])
        link_node = card.find("a", href=True)
        if not title_node or not link_node:
            continue
        title = clean(title_node.get_text(" "))
        detail_url = urljoin(url, link_node.get("href", ""))
        meta = card.select_one(".meta")
        location = clean(meta.get_text(" ")) if meta else ""
        body = clean(card.get_text(" "))
        if not title or not detail_url or len(body) < 100:
            continue
        identity = f"{src['Company']}|{detail_url}"
        job_id = hashlib.sha1(identity.lower().encode()).hexdigest()[:16]
        if job_id in seen:
            continue
        seen.add(job_id)
        city, province = "", ""
        loc_match = re.search(r"^(.+?),\s*([A-Z]{2})$", location)
        if loc_match:
            city, province = clean(loc_match.group(1)), loc_match.group(2)
        description = format_description(card.decode_contents())
        out.append(Job(
            job_id, title, src["Company"], description, TODAY,
            jobtype(title, body),
            category(title, description, src["Industry"], src["Company"]),
            detail_url, url, detail_url, "",
            normalize_work_arrangement(body, location, title),
            city, province, "Canada",
        ))
    print(f"MBS official careers page: {len(out)} current roles")
    return out

def saga_careers_rss_jobs(src):
    """Collect current Saga Communications postings from its official WP Job Manager RSS feed."""
    feed_url = "https://sagacom.com/?feed=job_feed&job_types=freelance%2Cfull-time%2Chybrid%2Cinternship%2Cpart-time%2Cpart-timetemporary%2Ctemporary&search_location&job_categories&search_keywords&author"
    try:
        response = req("GET", feed_url)
        root = ET.fromstring(response.text)
    except Exception as exc:
        print(f"Saga careers RSS request failed: {type(exc).__name__}")
        return []
    content_ns = "http://purl.org/rss/1.0/modules/content/"
    job_ns = "https://sagacom.com"
    out, seen = [], set()
    for item in root.findall(".//item"):
        def child_text(tag, namespace=None):
            node = item.find(f"{{{namespace}}}{tag}" if namespace else tag)
            return clean(node.text or "") if node is not None else ""
        title = child_text("title")
        detail_url = child_text("link")
        raw_html = item.findtext(f"{{{content_ns}}}encoded", default="")
        posted_raw = child_text("pubDate")
        location = child_text("location", job_ns)
        if not title or not detail_url or not raw_html:
            continue
        body = clean(BeautifulSoup(raw_html, "html.parser").get_text(" "))
        if len(body) < 80:
            continue
        try:
            posted = dtparser.parse(posted_raw).date()
        except Exception:
            continue
        probe = Job("", title, src["Company"], body, posted, jobtype(title, body), "", detail_url,
                    src["URL"], detail_url, "", "", "", "")
        if not job_is_fresh(probe):
            continue
        city, state = "", ""
        loc_match = re.search(r"^(.+?)(?:,|\\.)\\s*([A-Z]{2})$", location)
        if loc_match:
            city, state = clean(loc_match.group(1)), loc_match.group(2)
        identity = f"{src['Company']}|{detail_url}"
        job_id = hashlib.sha1(identity.lower().encode()).hexdigest()[:16]
        if job_id in seen:
            continue
        seen.add(job_id)
        description = format_description(raw_html)
        out.append(Job(
            job_id, title, src["Company"], description, posted,
            jobtype(title, body),
            category(title, description, src["Industry"], src["Company"]),
            detail_url, src["URL"], detail_url, "",
            normalize_work_arrangement(body, location, title),
            city, state, "United States",
        ))
    print(f"Saga official RSS careers feed: {len(out)} current roles")
    return out

def saga_distributed_direct(src):
    """Collect Saga jobs only from a small first-party employment allowlist.

    Do not enumerate Saga's station directory during a crawl. Saga operates many
    independently hosted local sites, so probing arbitrary station domains is
    intentionally excluded from the production path. Known first-party career
    pages can be expanded after they are verified outside the crawler.
    """
    pages = [
        "https://kmit.com/jobs/",
        "https://wnax.com/employment-opportunities/",
        "https://1017chuckfm.com/jobs/",
        "https://pureoldies1069.com/careers/",
        "https://wixy.com/jobs/",
        "https://mix945.com/jobs/",
        "https://myez997.com/jobs/",
    ]
    deadline = time.monotonic() + 25.0
    out, seen = [], set()

    for url in pages:
        if time.monotonic() >= deadline:
            break
        rr = _radiofix_fast_get(url, timeout=3)
        if not rr:
            continue
        try:
            final = str(getattr(rr, "url", "") or url)
            j = _radio_direct_detail(src, final, rr.text)
            if j and j.id not in seen:
                seen.add(j.id)
                out.append(j)
        except Exception:
            continue
    return out

def radio_recovery(src):
    company=clean(src.get("Company","")).lower()
    if company not in RADIO_RECOVERY_COMPANIES:
        return []
    extras={
      "cumulus media":["https://jobs.cumulusmedia.com/careers"],
      "educational media foundation":["https://www.klove.com/about/careers"],
      "bell media":["https://jobs.bell.ca/ca/en/c/media-jobs"],
      "evanov":["https://evanov.ca/careers"],
      "lotus":["https://www.lotuscorp.com/category/careers/"],
      "midwest communications":["https://midwestcareers.com/","https://recruiting.paylocity.com/recruiting/jobs/All/0cb3a074-2113-4e9e-a32d-27e40c132e62/Midwest-Communications"],
      "pattison media":["https://www.pattisonmedia.com/careers"],
      "rogers sports & media":["https://jobs.rogers.com/go/Rogers-Sports-and-Media/8824500/"],
      "stingray":["https://jobs.stingray.com/career-opportunities/"],
      "townsquare media":["https://careers.townsquaremedia.com/job-openings"],
      "stephens media group":["https://cherryfm.com/smg-jobs/"],
      "pamal broadcasting":["https://www.pamal.com/jobs1/jobs/","https://www.pamal.com/jobs1/catamount-radio-jobs/"],
    }
    starts=list(dict.fromkeys([src["URL"]]+extras.get(company,[])))
    details=set()
    for page in starts:
        try: r=req("GET",page)
        except Exception: continue
        final=str(getattr(r,"url","") or page)
        soup=BeautifulSoup(r.text,"html.parser")
        host=urlparse(final).netloc.lower()
        for a in soup.find_all("a",href=True):
            href=urljoin(final,a["href"]).split("#",1)[0]
            label=clean(a.get_text(" ")).lower()
            hp=urlparse(href)
            same=hp.netloc.lower()==host
            ext=any(x in hp.netloc.lower() for x in ("paylocity.com","icims.com","myworkdayjobs.com","jobs.rogers.com","greenhouse.io","lever.co"))
            if not (same or ext): continue
            p=hp.path.lower()
            if (re.search(r"/(?:job|jobs|career|careers|job-openings?)/",p)
                or re.search(r"/job/\d+",p)
                or label in {"view details","learn more","apply","apply now"}
                or any(k in label for k in ("producer","reporter","anchor","host","announcer","account executive","sales","engineer","technician","director","manager","coordinator","assistant"))):
                if href.rstrip("/") not in {s.rstrip("/") for s in starts}: details.add(href)
    out=[]; seen=set()
    for url in sorted(details):
        try:
            rr=req("GET",url); final=str(getattr(rr,"url","") or url)
            j=_radio_recovery_job(src,final,rr.text)
            if j and j.id not in seen: seen.add(j.id); out.append(j)
        except Exception: continue
    return out


V23_RADIO_TARGETS = {
    "audacy",
    "townsquare media",
    "hubbard broadcasting",
    "midwest communications",
    "educational media foundation",
}

def _v23_detail_candidates(base_url, raw):
    soup = BeautifulSoup(raw, "html.parser")
    out = set()
    base_host = urlparse(base_url).netloc.lower()

    for a in soup.find_all("a", href=True):
        href = urljoin(base_url, a["href"]).split("#", 1)[0]
        label = clean(a.get_text(" ")).lower()
        p = urlparse(href)
        host = p.netloc.lower()
        path = p.path.lower()
        query = p.query.lower()

        known_job_host = any(x in host for x in (
            "icims.com", "greenhouse.io", "lever.co", "paylocity.com",
            "adp.com", "myworkdayjobs.com",
        ))
        job_path = (
            re.search(r"/jobs?/\d+", path)
            or "/job/" in path
            or "/jobs/" in path
            or "jobid=" in query
            or "jobid=" in href.lower()
            or "gh_jid=" in href.lower()
        )
        job_label = any(k in label for k in (
            "apply", "view job", "view details", "learn more",
            "producer", "reporter", "anchor", "host", "engineer",
            "account executive", "sales", "program director",
            "on-air", "personality", "technician", "coordinator",
        ))

        if (host == base_host or known_job_host) and (job_path or job_label):
            out.add(href)
    return out


def audacy_v23(src):
    """Enumerate Audacy iCIMS public search pages and detail pages."""
    starts = [
        src["URL"],
        "https://careers-audacy.icims.com/jobs/search?ss=1",
    ]
    details = set()
    seen = set()

    # iCIMS search pages can paginate by pr= page number.
    for page_num in range(1, 26):
        for root in starts[:1]:
            sep = "&" if "?" in root else "?"
            page = root if page_num == 1 else f"{root}{sep}pr={page_num}"
            if page in seen:
                continue
            seen.add(page)
            try:
                r = req("GET", page)
            except Exception:
                continue
            final = str(getattr(r, "url", "") or page)
            found = _v23_detail_candidates(final, r.text)
            # Also pull canonical iCIMS job paths from raw HTML/JSON.
            for m in re.finditer(
                r'https?://careers-audacy\.icims\.com/jobs/\d+/[^"\'<>\s]+',
                r.text, re.I
            ):
                found.add(m.group(0).replace("\\/", "/"))
            for m in re.finditer(r'["\'](/jobs/\d+/[^"\']+)["\']', r.text, re.I):
                found.add(urljoin(final, m.group(1)))
            if not found and page_num > 2:
                break
            details.update(found)

    out, ids = [], set()
    for url in sorted(details):
        try:
            rr = req("GET", url)
            final = str(getattr(rr, "url", "") or url)
            j = _radio_recovery_job(src, final, rr.text)
            if j and j.id not in ids:
                ids.add(j.id)
                out.append(j)
        except Exception:
            continue
    return out


def townsquare_v23(src):
    """Use Townsquare's public career pages and Greenhouse job IDs."""
    roots = [
        src["URL"],
        "https://careers.townsquaremedia.com/job-openings/",
    ]
    details = set()
    for root in roots:
        try:
            r = req("GET", root)
        except Exception:
            continue
        final = str(getattr(r, "url", "") or root)
        details.update(_v23_detail_candidates(final, r.text))
        # Their branded careers site exposes Greenhouse IDs as gh_jid.
        for m in re.finditer(r'gh_jid(?:=|%3D)(\d+)', r.text, re.I):
            jid = m.group(1)
            details.add(f"https://careers.townsquaremedia.com/job-openings/?gh_jid={jid}")
    out, ids = [], set()
    for url in sorted(details):
        try:
            rr = req("GET", url)
            j = _radio_recovery_job(src, str(getattr(rr, "url", "") or url), rr.text)
            if j and j.id not in ids:
                ids.add(j.id); out.append(j)
        except Exception:
            continue
    return out


def _hubbard_adp_job_code(detail_raw):
    """Return the public Hubbard job code shown near the title."""
    lines = [clean(line) for line in str(detail_raw or "").splitlines() if clean(line)]
    for line in lines[1:6]:
        match = re.fullmatch(r"#?([A-Z0-9]+-[0-9]{3,})", line, re.I)
        if match:
            return match.group(1).upper()
    return ""


def hubbard_adp_cx_rendered(src):
    """Enumerate Hubbard's public ADP CX results through its rendered UI."""
    if sync_playwright is None:
        return []

    out, seen = [], set()
    start = src["URL"]
    try:
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True)
            page = browser.new_page(viewport={"width": 1365, "height": 900})
            page.goto(start, wait_until="domcontentloaded", timeout=45000)
            page.wait_for_timeout(2500)
            search = page.get_by_role("button", name=re.compile(r"^Search$", re.I))
            if search.count():
                search.first.click()
            try:
                page.get_by_text(
                    re.compile(r"Search results loaded|jobs found", re.I)
                ).wait_for(timeout=12000)
            except Exception:
                # Some ADP tenants render cards without the status announcement.
                # Continue to inspect headings/buttons and report zero if no cards load.
                print("Advance Local ADP CX: search status marker missing; checking rendered cards")
            page.wait_for_timeout(800)

            test_mode = os.getenv("MJR_TEST_MODE", "false").lower() == "true"
            targeted_hubbard = (
                test_mode
                and "hubbard broadcasting"
                in os.getenv("MJR_TEST_COMPANIES", "").lower()
            )
            # A Hubbard-only test walks the full bounded board so it verifies
            # pagination and every currently rendered result without touching
            # production feed files.
            page_limit = 2 if targeted_hubbard else (1 if test_mode else 6)
            card_limit = 2 if targeted_hubbard else (1 if test_mode else 10)
            for page_number in range(1, page_limit + 1):
                headings = page.get_by_role("heading")
                cards, occurrences = [], {}
                for idx in range(headings.count()):
                    try:
                        title = clean(headings.nth(idx).inner_text(timeout=1000))
                        matches = page.get_by_role("button", name=title, exact=True)
                        if title and matches.count():
                            occurrence = occurrences.get(title, 0)
                            cards.append((title, occurrence))
                            occurrences[title] = occurrence + 1
                    except Exception:
                        continue

                print("Hubbard ADP CX page {}: {} result cards".format(page_number, len(cards)))
                for title, occurrence in cards[:card_limit]:
                    apply_opened = False
                    stage = "open result card"
                    try:
                        page.get_by_role("button", name=title, exact=True).nth(
                            occurrence
                        ).click(timeout=10000, force=True)
                        stage = "wait for detail panel"
                        detail_panel = page.locator(".details-main-section")
                        detail_panel.wait_for(state="visible", timeout=15000)
                        page.wait_for_function(
                            """(expected) => {
                                const panel = document.querySelector('.details-main-section');
                                const firstLine = panel?.innerText?.trim().split(/\\r?\\n/)[0]?.trim();
                                return firstLine === expected;
                            }""",
                            arg=title,
                            timeout=10000,
                        )
                        stage = "read detail panel"
                        detail_raw = detail_panel.inner_text(timeout=10000)
                        if len(clean(detail_raw)) < 200:
                            continue

                        lines = [
                            clean(line) for line in detail_raw.splitlines()
                            if clean(line)
                        ]
                        req_id = _hubbard_adp_job_code(detail_raw)
                        if not req_id:
                            raise ValueError("Rendered detail did not expose a stable Hubbard job code")
                        if req_id in seen:
                            continue
                        seen.add(req_id)

                        location = next(
                            (
                                line for line in lines
                                if re.search(r",\s*(?:United States|Canada)$", line, re.I)
                            ),
                            "",
                        )
                        description = format_description(detail_raw)
                        if len(strip_html(description)) < 200:
                            continue
                        city, state, country = _split_adp_location(location)
                        if not country:
                            country = infer_country(
                                location, src["Company"], detail_raw
                            )
                        saved = load_state().get(
                            req_id.lower(), {}
                        ).get("job", {})
                        posted = pdate(saved.get("date")) or TODAY
                        out.append(
                            Job(
                                req_id, title, src["Company"], description,
                                posted, jobtype(title, description),
                                category(
                                    title, description, src["Industry"],
                                    src["Company"],
                                ),
                                start + "#job-" + quote(req_id, safe=""),
                                start, "", "",
                                normalize_work_arrangement(
                                    description, location, title
                                ),
                                city, state, country,
                            )
                        )
                    except Exception as exc:
                        print(
                            "Hubbard ADP rendered detail skipped ({}): {}".format(
                                title[:70], "{} ({})".format(stage, clean(str(exc))[:180])
                            )
                        )
                    finally:
                        if apply_opened and "/auth" in page.url.lower():
                            try:
                                page.go_back(
                                    wait_until="commit", timeout=8000
                                )
                                page.wait_for_timeout(250)
                            except Exception:
                                pass

                print("Hubbard ADP CX page {}: collected={}".format(page_number, len(out)))
                if page_number >= page_limit:
                    break
                next_page = page.get_by_role(
                    "button", name="Page {}".format(page_number + 1), exact=True
                )
                if not next_page.count() or not next_page.is_enabled():
                    break
                previous_titles = [title for title, _ in cards]
                next_page.click(timeout=10000)
                # ADP renders the result list inside a component whose DOM is
                # not consistently visible to page.evaluate. Poll through
                # Playwright's role locators, which pierce the component tree.
                deadline = time.monotonic() + 15
                page_changed = False
                while time.monotonic() < deadline:
                    current_headings = page.get_by_role("heading")
                    current_titles = []
                    for idx in range(current_headings.count()):
                        try:
                            current_title = clean(
                                current_headings.nth(idx).inner_text(timeout=500)
                            )
                            if current_title and page.get_by_role(
                                "button", name=current_title, exact=True
                            ).count():
                                current_titles.append(current_title)
                        except Exception:
                            continue
                    if current_titles and current_titles != previous_titles:
                        page_changed = True
                        break
                    page.wait_for_timeout(250)
                if not page_changed:
                    raise TimeoutError(
                        "ADP result headings did not change after selecting page {}".format(
                            page_number + 1
                        )
                    )
            browser.close()
    except Exception as exc:
        print(
            "Hubbard ADP CX render unavailable: {}: {}".format(
                type(exc).__name__, clean(str(exc))[:160]
            )
        )
        return out

    return out


def hubbard_adp_cx(src):
    """Recover Hubbard jobs from its ADP CX board.

    Hubbard's ADP CX listing is a client-rendered shell and its private browser
    list call is not stable enough to treat as a public crawler contract.
    Search engines and Hubbard's station/community career pages do, however,
    expose the canonical ADP reqId detail URLs. Seed those verified public
    requisition URLs, then let ADP's own detail pages/schema provide the job.
    The older rendered-board recovery remains as the automatic fallback.
    """
    out = hubbard_adp_cx_rendered(src)
    seen = {j.url.rstrip("/").lower() for j in out if j.url}

    # Current canonical Hubbard requisitions independently exposed by public
    # station/community job pages. These are only seeds; each ADP detail page
    # must still parse as a fresh JobPosting before entering the feed.
    seed_ids = {
        "5001222833906",  # Director - Rochester
        "5001217681406",  # Multiplatform News Producer - Albany
        "5001217673806",  # Media Sales Associate - Albany
        "5001211060606",  # Multimedia Journalist/Newscast Producer - Rochester
        "5001205181406",  # Reporter/Anchor - Albany
    }

    # Preserve any requisition IDs that ADP chooses to expose in the listing
    # shell/application state.
    try:
        landing = req("GET", src["URL"])
        raw = html.unescape(landing.text or "").replace("\\/", "/")
        for m in re.finditer(r'(?i)reqId(?:%3D|=|["\']?\s*[:=]\s*["\'])(500\d{10})', raw):
            seed_ids.add(m.group(1))
        for m in re.finditer(r'(?i)["\'](?:jobId|requisitionId|reqId)["\']\s*:\s*["\']?(500\d{10})', raw):
            seed_ids.add(m.group(1))
    except Exception:
        pass

    for jid in sorted(seed_ids):
        url = (
            "https://myjobs.adp.com/hubbardbroadcasting/cx/job-details"
            f"?reqId={jid}"
        )
        try:
            rr = req("GET", url)
            final = str(getattr(rr, "url", "") or url)
            j = _job_from_detail(src, final, rr.text)
            if not j:
                j = _radio_recovery_job(src, final, rr.text)
            key = j.url.rstrip("/").lower() if j else ""
            if j and key not in seen:
                seen.add(key)
                out.append(j)
        except Exception:
            continue

    # Also retain the older public-board discovery path. It can automatically
    # pick up additional jobs whenever ADP exposes detail URLs in rendered HTML.
    for j in hubbard_v23(src):
        if j.url.rstrip("/").lower() not in seen:
            seen.add(j.url.rstrip("/").lower())
            out.append(j)

    return out

def hubbard_v23(src):
    """Recover Hubbard's newer ADP CX job-detail links from the public board."""
    roots = [
        src["URL"],
        "https://myjobs.adp.com/hubbardbroadcasting/cx/job-listing",
    ]
    details = set()
    for root in roots:
        try:
            r = req("GET", root)
        except Exception:
            continue
        final = str(getattr(r, "url", "") or root)
        details.update(_v23_detail_candidates(final, r.text))
        # Capture ADP CX detail URLs and requisition IDs embedded in JS.
        for m in re.finditer(
            r'https?://myjobs\.adp\.com/hubbardbroadcasting/cx/job-details\?[^"\'<>\s]+',
            r.text, re.I
        ):
            details.add(m.group(0).replace("\\/", "/").replace("&amp;", "&"))
        for m in re.finditer(r'jobId["\']?\s*[:=]\s*["\']([^"\']+)["\']', r.text, re.I):
            jid = m.group(1)
            details.add(
                "https://myjobs.adp.com/hubbardbroadcasting/cx/job-details"
                f"?reqId={jid}"
            )
    out, ids = [], set()
    for url in sorted(details):
        try:
            rr = req("GET", url)
            j = _radio_recovery_job(src, str(getattr(rr, "url", "") or url), rr.text)
            if j and j.id not in ids:
                ids.add(j.id); out.append(j)
        except Exception:
            continue
    return out


def midwest_v23(src):
    """Enumerate Midwest Careers' JavaScript WP Job Manager board.

    The public homepage intentionally contains no server-rendered listings.
    WP Job Manager loads them from /jm-ajax/get_listings/; collect those
    returned detail URLs first, then retain the older Paylocity/direct-page
    discovery as a fallback.
    """
    roots = [
        "https://midwestcareers.com/",
        "https://recruiting.paylocity.com/recruiting/jobs/All/0cb3a074-2113-4e9e-a32d-27e40c132e62/Midwest-Communications",
    ]
    details = set()

    # Primary source: the AJAX endpoint used by the visible Midwest Careers
    # listings UI. Bound pagination so a site change cannot create a runaway.
    ajax = "https://midwestcareers.com/jm-ajax/get_listings/"
    for page_num in range(1, 11):
        try:
            r = req(
                "POST",
                ajax,
                data={
                    "action": "get_listings",
                    "search_keywords": "",
                    "search_location": "",
                    "search_categories[]": "",
                    "filter_job_type[]": "",
                    "per_page": "50",
                    "page": str(page_num),
                    "orderby": "featured",
                    "order": "DESC",
                    "show_pagination": "false",
                },
                headers={
                    "X-Requested-With": "XMLHttpRequest",
                    "Referer": "https://midwestcareers.com/",
                },
            )
            payload = r.json()
        except Exception:
            break

        raw = ""
        if isinstance(payload, dict):
            raw = str(payload.get("html") or payload.get("data") or "")
        elif isinstance(payload, str):
            raw = payload
        if not raw:
            break

        before = len(details)
        soup = BeautifulSoup(raw, "html.parser")
        for a in soup.find_all("a", href=True):
            href = urljoin("https://midwestcareers.com/", a["href"]).split("#", 1)[0]
            p = urlparse(href)
            if p.netloc.lower() not in {"midwestcareers.com", "www.midwestcareers.com"}:
                continue
            if re.search(r"/(?:job|jobs)/[^/?#]+/?$", p.path, re.I):
                details.add(href)

        # Also catch links serialized inside response fragments.
        for m in re.finditer(
            r'https?://(?:www\.)?midwestcareers\.com/(?:job|jobs)/[^"\'< >]+',
            raw,
            re.I,
        ):
            details.add(html.unescape(m.group(0)).rstrip("\\/,.;)"))

        # WP Job Manager normally reports whether another page exists.
        max_num_pages = 0
        if isinstance(payload, dict):
            try:
                max_num_pages = int(payload.get("max_num_pages") or 0)
            except Exception:
                max_num_pages = 0
        if (max_num_pages and page_num >= max_num_pages) or len(details) == before:
            break

    # Fallback discovery preserves compatibility if Midwest changes the AJAX
    # endpoint or temporarily exposes links directly in either public board.
    for root in roots:
        try:
            r = req("GET", root)
        except Exception:
            continue
        final = str(getattr(r, "url", "") or root)
        details.update(_v23_detail_candidates(final, r.text))
        for m in re.finditer(
            r'https?://recruiting\.paylocity\.com/recruiting/jobs/Details/\d+/[^"\'< >]+',
            r.text,
            re.I,
        ):
            details.add(m.group(0).replace("\\/", "/"))

    out, ids = [], set()
    for url in sorted(details):
        try:
            rr = req("GET", url)
            final = str(getattr(rr, "url", "") or url)
            j = _radio_recovery_job(src, final, rr.text)
            if not j:
                j = _job_from_detail(src, final, rr.text)
            if j and j.id not in ids:
                ids.add(j.id)
                out.append(j)
        except Exception:
            continue
    return out


def emf_v23(src):
    """Enumerate K-LOVE/EMF branded careers pages and any linked ATS detail URLs."""
    roots = [
        src["URL"],
        "https://www.klove.com/about/careers",
    ]
    details = set()
    for root in roots:
        try:
            r = req("GET", root)
        except Exception:
            continue
        final = str(getattr(r, "url", "") or root)
        details.update(_v23_detail_candidates(final, r.text))
        # Catch job URLs embedded in Next.js JSON.
        for m in re.finditer(
            r'https?://[^"\'<>\s]+(?:job|career)[^"\'<>\s]+',
            r.text, re.I
        ):
            u = m.group(0).replace("\\/", "/").replace("\\u0026", "&")
            if any(x in u.lower() for x in ("klove", "icims", "job", "career")):
                details.add(u)
    out, ids = [], set()
    for url in sorted(details):
        try:
            rr = req("GET", url)
            j = _radio_recovery_job(src, str(getattr(rr, "url", "") or url), rr.text)
            if j and j.id not in ids:
                ids.add(j.id); out.append(j)
        except Exception:
            continue
    return out


def radio_targeted_v23(src):
    company = clean(src.get("Company", "")).lower()
    if company == "audacy":
        return audacy_v23(src)
    if company == "townsquare media":
        return townsquare_v23(src)
    if company == "hubbard broadcasting":
        return hubbard_v23(src)
    if company == "midwest communications":
        return midwest_v23(src)
    if company == "educational media foundation":
        return emf_v23(src)
    return []


V25_FAST_RADIO_TARGETS = {
    "audacy",
    "educational media foundation",
}

def _v25_collect_job_links(base_url, raw, host_hint=None, max_links=80):
    """Extract likely job-detail links from HTML/JSON without brute-force probing."""
    soup = BeautifulSoup(raw, "html.parser")
    links = []
    seen = set()

    def add(u):
        if not u:
            return
        u = urljoin(base_url, u).replace("\\/", "/").replace("&amp;", "&")
        if u in seen:
            return
        if host_hint and host_hint not in urlparse(u).netloc.lower():
            return
        low = u.lower()
        if not (
            re.search(r"/jobs/\d+", low)
            or "/job-details" in low
            or "jobid=" in low
            or "gh_jid=" in low
        ):
            return
        seen.add(u)
        links.append(u)

    for a in soup.find_all("a", href=True):
        add(a.get("href"))

    for m in re.finditer(r'https?://[^"\'<>\s]+', raw, re.I):
        add(m.group(0))

    for m in re.finditer(r'["\'](/jobs/\d+/[^"\']+)["\']', raw, re.I):
        add(m.group(1))

    return links[:max_links]


def _v25_fetch_details(src, links, max_jobs=80):
    out, ids = [], set()
    for url in links[:max_jobs]:
        try:
            r = req("GET", url)
        except Exception:
            continue
        final = str(getattr(r, "url", "") or url)
        j = _radio_recovery_job(src, final, r.text)
        if j and j.id not in ids:
            ids.add(j.id)
            out.append(j)
    return out


def audacy_v25(src):
    """Discover Audacy iCIMS jobs from search/list pages only; no numeric ID scan."""
    root = "https://careers-audacy.icims.com/jobs/search?ss=1"
    all_links = []
    seen = set()

    for page_num in range(1, 9):
        page = root if page_num == 1 else f"{root}&pr={page_num}"
        try:
            r = req("GET", page)
        except Exception:
            continue
        final = str(getattr(r, "url", "") or page)
        links = _v25_collect_job_links(
            final, r.text, host_hint="careers-audacy.icims.com", max_links=100
        )
        new_links = [u for u in links if u not in seen]
        if not new_links and page_num > 2:
            break
        for u in new_links:
            seen.add(u)
            all_links.append(u)

    return _v25_fetch_details(src, all_links, max_jobs=120)


def emf_v25(src):
    """Preserve EMF success using listing discovery, not 200+ ID probes."""
    root = "https://careers-kloveair1.icims.com/jobs/search?ss=1"
    all_links = []
    seen = set()

    for page_num in range(1, 6):
        page = root if page_num == 1 else f"{root}&pr={page_num}"
        try:
            r = req("GET", page)
        except Exception:
            continue
        final = str(getattr(r, "url", "") or page)
        links = _v25_collect_job_links(
            final, r.text, host_hint="careers-kloveair1.icims.com", max_links=100
        )
        new_links = [u for u in links if u not in seen]
        if not new_links and page_num > 2:
            break
        for u in new_links:
            seen.add(u)
            all_links.append(u)

    return _v25_fetch_details(src, all_links, max_jobs=80)


def radio_direct_v25(src):
    company = clean(src.get("Company", "")).lower()
    if company == "audacy":
        return audacy_v25(src)
    if company == "educational media foundation":
        return emf_v25(src)
    return []


V26_EMF_NARROW_SCAN = True

def emf_v26_narrow(src):
    """
    Narrow fallback scan for EMF/K-LOVE only.
    Keeps v25 fast discovery first, then probes a small recent iCIMS ID window
    to recover jobs that are live but not enumerable from search pages.
    """
    out = emf_v25(src)
    if out:
        return out

    seen = set()
    recovered = []

    # Narrow range centered around the IDs that produced the 7 v24 jobs.
    # This is intentionally much smaller than v24's 2280-2480 scan.
    for jid in range(2310, 2361):
        url = f"https://careers-kloveair1.icims.com/jobs/{jid}/job?in_iframe=1"
        try:
            r = req("GET", url)
        except Exception:
            continue

        final = str(getattr(r, "url", "") or url)
        raw = r.text
        soup = BeautifulSoup(raw, "html.parser")
        txt = clean(soup.get_text(" "))
        low = txt.lower()

        if (
            len(txt) < 250
            or "job locations" not in low
            or not any(k in low for k in ("posted date", "job id", "overview"))
        ):
            continue

        j = _radio_recovery_job(src, final, raw)
        if j and j.id not in seen:
            seen.add(j.id)
            recovered.append(j)

    return recovered


V27_STRUCTURED_TEST_COMPANIES = {
    "gray television",
    "salem media group",
    "educational media foundation",
    "midwest communications",
    "associated press",
    "wall street journal",
    "woodward communications",
    "washington post",
    "newsmax",
}

def _v27_jsonld_objects(raw):
    """Yield JSON-LD objects from a page, flattening @graph and arrays."""
    soup = BeautifulSoup(raw, "html.parser")
    for tag in soup.find_all("script", attrs={"type": re.compile(r"application/ld\+json", re.I)}):
        payload = tag.string or tag.get_text()
        if not payload:
            continue
        payload = payload.strip()
        try:
            data = json.loads(payload)
        except Exception:
            # Some sites include multiple JSON values or stray control chars.
            try:
                payload2 = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", payload)
                data = json.loads(payload2)
            except Exception:
                continue

        stack = data if isinstance(data, list) else [data]
        while stack:
            obj = stack.pop()
            if isinstance(obj, list):
                stack.extend(obj)
            elif isinstance(obj, dict):
                graph = obj.get("@graph")
                if isinstance(graph, list):
                    stack.extend(graph)
                yield obj


def _v27_is_jobposting(obj):
    typ = obj.get("@type")
    if isinstance(typ, list):
        vals = [str(x).lower() for x in typ]
    else:
        vals = [str(typ).lower()]
    return "jobposting" in vals


def _v27_location_from_ld(obj):
    loc = obj.get("jobLocation")
    if not loc:
        return ""
    if isinstance(loc, list):
        loc = loc[0] if loc else {}
    if not isinstance(loc, dict):
        return clean(str(loc))
    addr = loc.get("address", loc)
    if not isinstance(addr, dict):
        return clean(str(addr))
    bits = [
        addr.get("addressLocality"),
        addr.get("addressRegion"),
        addr.get("postalCode"),
        addr.get("addressCountry"),
    ]
    return clean(", ".join(str(x) for x in bits if x))


def _v27_job_from_jsonld(src, page_url, obj):
    title = clean(str(obj.get("title") or obj.get("name") or ""))
    desc_html = obj.get("description") or ""
    if isinstance(desc_html, (dict, list)):
        desc_html = json.dumps(desc_html, ensure_ascii=False)
    desc = format_description(str(desc_html))
    if not title or len(desc) < 40:
        return None

    pd = pdate(obj.get("datePosted")) or TODAY
    if pd < CUTOFF:
        return None

    valid_through = pdate(obj.get("validThrough"))
    loc = _v27_location_from_ld(obj)

    employment = obj.get("employmentType") or ""
    if isinstance(employment, list):
        employment = ", ".join(str(x) for x in employment)
    employment = clean(str(employment))

    apply_url = clean(str(obj.get("url") or page_url))
    if apply_url.startswith("/"):
        apply_url = urljoin(page_url, apply_url)

    ident = obj.get("identifier") or {}
    jid = ""
    if isinstance(ident, dict):
        jid = clean(str(ident.get("value") or ident.get("name") or ""))
    elif ident:
        jid = clean(str(ident))
    if not jid:
        jid = hashlib.sha1(apply_url.encode()).hexdigest()[:16]

    return Job(
        jid,
        title,
        src["Company"],
        desc,
        pd,
        jobtype(title, employment),
        category(title, desc, src.get("Industry", ""), src["Company"]),
        apply_url,
        src["URL"],
        src["URL"],
        "",
        normalize_work_arrangement(desc, loc),
        loc,
        "",
        infer_country(loc, src["Company"], desc),
        valid_through,
    )

def _v27_discover_detail_links(base_url, raw, max_links=120):
    """Find likely job-detail URLs from ordinary HTML plus embedded JSON."""
    soup = BeautifulSoup(raw, "html.parser")
    out, seen = [], set()
    base_host = urlparse(base_url).netloc.lower()

    def add(href, label=""):
        if not href:
            return
        u = urljoin(base_url, href).replace("\\/", "/").replace("&amp;", "&").split("#", 1)[0]
        if u in seen:
            return
        p = urlparse(u)
        host = p.netloc.lower()
        low = u.lower()
        lab = clean(label).lower()

        jobish = (
            re.search(r"/jobs?/\d+", low)
            or "/job/" in low
            or "/careers/job" in low
            or "/job-details" in low
            or "gh_jid=" in low
            or "jobid=" in low
            or "reqid=" in low
            or "career" in low and any(k in lab for k in ("apply", "view", "details", "job"))
        )
        trusted_host = (
            host == base_host
            or any(x in host for x in (
                "icims.com", "greenhouse.io", "lever.co", "paylocity.com",
                "adp.com", "myworkdayjobs.com", "dayforcehcm.com",
                "successfactors.com", "oraclecloud.com"
            ))
        )
        if jobish and trusted_host:
            seen.add(u)
            out.append(u)

    for a in soup.find_all("a", href=True):
        add(a.get("href"), a.get_text(" "))

    for m in re.finditer(r'https?://[^"\'<>\s]+', raw, re.I):
        add(m.group(0), "")

    return out[:max_links]


def structured_jobs_v27(src):
    """
    JBoard-style fallback:
      listing/source URL -> discover likely job-detail URLs -> parse JSON-LD JobPosting.
    No ATS-specific field mapping required.
    """
    start = clean(src.get("URL", ""))
    if not start:
        return []

    pages = [start]
    seen_pages = set()
    detail_links = []
    jobs, ids = [], set()

    # Crawl only a few listing pages to stay bounded.
    for page in pages[:8]:
        if page in seen_pages:
            continue
        seen_pages.add(page)
        try:
            r = req("GET", page)
        except Exception:
            continue
        final = str(getattr(r, "url", "") or page)

        # If listing page itself contains JobPosting JSON-LD, ingest it.
        for obj in _v27_jsonld_objects(r.text):
            if _v27_is_jobposting(obj):
                j = _v27_job_from_jsonld(src, final, obj)
                if j and j.id not in ids:
                    ids.add(j.id)
                    jobs.append(j)

        detail_links.extend(_v27_discover_detail_links(final, r.text, max_links=120))

    # Follow only discovered likely detail pages.
    for url in detail_links[:120]:
        try:
            r = req("GET", url)
        except Exception:
            continue
        final = str(getattr(r, "url", "") or url)

        page_had_job = False
        for obj in _v27_jsonld_objects(r.text):
            if not _v27_is_jobposting(obj):
                continue
            page_had_job = True
            j = _v27_job_from_jsonld(src, final, obj)
            if j and j.id not in ids:
                ids.add(j.id)
                jobs.append(j)

        # If no JSON-LD is present, do not invent a job from generic page text here.
        # Older radio recovery logic remains available after this fallback.
        if not page_had_job:
            continue

    return jobs


# ============================================================
# v28 SAFE TEST / PRODUCTION CONTROLS
# ============================================================
MJR_TEST_COMPANIES = {
    clean(x).lower()
    for x in os.getenv("MJR_TEST_COMPANIES", "").split(",")
    if clean(x)
}
MJR_TARGET_COMPANIES = {
    clean(x).lower()
    for x in os.getenv("MJR_TARGET_COMPANIES", "").split(",")
    if clean(x)
}
MJR_REQUEST_DELAY_MIN = float(os.getenv("MJR_REQUEST_DELAY_MIN", "0.20"))
MJR_REQUEST_DELAY_MAX = float(os.getenv("MJR_REQUEST_DELAY_MAX", "0.65"))
MJR_DOMAIN_REQUEST_CAP = int(os.getenv("MJR_DOMAIN_REQUEST_CAP", "175"))
_v28_domain_counts = {}

def _company_test_key(value):
    """Normalize company names used by targeted tests without changing feed labels."""
    key = clean(value).lower()
    key = re.sub(r"\s*/\s*", "/", key)
    aliases = {
        "disney/abc": "disney/abc",
        "disney / abc": "disney/abc",
        "abc": "disney/abc",
        "abc news": "disney/abc",
        "the walt disney company / abc": "disney/abc",
        "the walt disney company/abc": "disney/abc",
        "paramount": "paramount",
        "paramount global": "paramount",
        "paramount pictures": "paramount",
        "paramount skydance": "paramount",
        "paramount, a skydance corporation": "paramount",
        "fox": "fox",
        "fox corporation": "fox",
        "fox careers": "fox",
        "fox television stations": "fox",
        "fox tv stations": "fox",
        "fox entertainment": "fox",
        "fox news media": "fox",
        "townsquare": "townsquare",
        "townsquare media": "townsquare",
        "townsquare media, inc.": "townsquare",
        "townsquare media inc": "townsquare",
        "townsquare interactive": "townsquare",
        "townsquare ignite": "townsquare",
        "wsj/dow jones": "wsj/dow jones",
        "wall street journal / dow jones": "wsj/dow jones",
        "wall street journal/dow jones": "wsj/dow jones",
        "dow jones": "wsj/dow jones",
        "wall street journal": "wsj/dow jones",
    }
    # Future-proof Paramount source labels while keeping unrelated CBS rows
    # isolated unless they are explicitly part of the Paramount source row.
    if key.startswith("paramount ") or key.startswith("paramount,"):
        return "paramount"
    if key.startswith("townsquare ") or key.startswith("townsquare,"):
        return "townsquare"
    return aliases.get(key, key)

MJR_TARGET_COMPANY_KEYS = {
    _company_test_key(x)
    for x in MJR_TARGET_COMPANIES
}

def _v28_source_enabled(src):
    if not MJR_TEST_COMPANIES:
        return True
    source_key = _company_test_key(src.get("Company", ""))
    test_keys = {_company_test_key(x) for x in MJR_TEST_COMPANIES}
    return source_key in test_keys

def _v28_before_request(url):
    host = urlparse(url).netloc.lower()
    count = _v28_domain_counts.get(host, 0)

    # Paramount has a very large active SuccessFactors board. Its listing is
    # pre-filtered by posting date before detail pages are requested, so allow
    # enough requests to complete the current 21-day set without weakening the
    # 175-request protection used by every other source.
    host_cap = MJR_DOMAIN_REQUEST_CAP
    if host in {"careers.paramount.com", "www.careers.paramount.com"}:
        host_cap = max(host_cap, int(os.getenv("MJR_PARAMOUNT_REQUEST_CAP", "300")))

    # Hallmark exposes three official UKG boards on one host. Corporate can have
    # hundreds of stale detail IDs, so allow the shared host budget to reach the
    # Creative and Internship boards after Corporate has been enumerated.
    if host == "recruiting2.ultipro.com":
        host_cap = max(host_cap, int(os.getenv("MJR_HALLMARK_UKG_REQUEST_CAP", "1200")))

    # NBCUniversal publishes a large current inventory through SmartRecruiters.
    # The collector first filters list summaries by date and US/Canada location,
    # then follows only qualifying detail refs. Give that verified, bounded
    # collector enough room to finish without weakening the global default.
    if host == "api.smartrecruiters.com":
        host_cap = max(host_cap, int(os.getenv("MJR_SMARTRECRUITERS_REQUEST_CAP", "350")))

    # Hearst Television and Hearst Newspapers use different Oracle sites on
    # the same hostname. The domain counter is shared, so the normal per-source
    # allowance can be exhausted by the first site before the second begins.
    if host == "eevd.fa.us6.oraclecloud.com":
        host_cap = max(host_cap, int(os.getenv("MJR_HEARST_ORACLE_REQUEST_CAP", "400")))

    # Dow Jones has a large Workday board. The collector filters listings by
    # postedOn before requesting details, so permit enough requests for the
    # current window without changing the default cap for other tenants.
    if host == "dowjones.wd1.myworkdayjobs.com":
        host_cap = max(host_cap, int(os.getenv("MJR_DOWJONES_WORKDAY_REQUEST_CAP", "350")))

    if count >= host_cap:
        raise RuntimeError(f"v28 domain request cap reached for {host}: {host_cap}")
    _v28_domain_counts[host] = count + 1
    lo = max(0.0, MJR_REQUEST_DELAY_MIN)
    hi = max(lo, MJR_REQUEST_DELAY_MAX)
    if hi:
        time.sleep(random.uniform(lo, hi))

def _v28_backoff_seconds(attempt):
    return min(12.0, 1.5 * (2 ** attempt)) + random.uniform(0.0, 0.75)

def associated_press(src):
    """Read AP's public SuccessFactors board and JobPosting microdata."""
    base = "https://careers.ap.org/go/View-All-Jobs/4304700/"
    pages, seen_pages, detail_urls = [base], set(), set()
    while pages and len(seen_pages) < 8:
        page = pages.pop(0)
        if page in seen_pages:
            continue
        seen_pages.add(page)
        response = req("GET", page)
        soup = BeautifulSoup(response.text, "html.parser")
        for anchor in soup.find_all("a", href=True):
            url = urljoin(base, anchor["href"]).split("#", 1)[0]
            parsed = urlparse(url)
            if parsed.netloc.lower() != "careers.ap.org":
                continue
            if re.fullmatch(r"/job/[^/]+/\d+/?", parsed.path):
                detail_urls.add(url.split("?", 1)[0])
            elif parsed.path.startswith("/go/View-All-Jobs/4304700/"):
                if url not in seen_pages:
                    pages.append(url)

    out = []
    for url in sorted(detail_urls)[:120]:
        response = req("GET", url)
        soup = BeautifulSoup(response.text, "html.parser")

        def field(name):
            node = soup.select_one(f'[itemprop="{name}"]')
            return clean(node.get("content") or node.get_text(" ", strip=True)) if node else ""

        posted = pdate(field("datePosted"))
        title = field("title")
        country = field("addressCountry").upper()
        node = soup.select_one('[itemprop="description"]')
        description = format_description(str(node)) if node else ""
        role_type = jobtype(title, strip_html(description))
        if (
            not posted or posted < CUTOFF
            or (TODAY - posted).days >= retention_days(role_type)
            or country not in {"US", "CA"}
            or not title or len(strip_html(description)) < 200
        ):
            continue
        identifier = re.search(r"/(\d+)/?$", urlparse(url).path).group(1)
        out.append(Job(
            identifier, title, src["Company"], description, posted, role_type,
            category(title, description, src.get("Industry") or "Journalism", src["Company"]),
            url, base, "https://www.ap.org/", "",
            normalize_work_arrangement(description, field("addressLocality")),
            field("addressLocality"), field("addressRegion"), country,
        ))
    return out


def graham_media_jobs(src):
    """Collect dated job articles from Graham Media's rendered careers page."""
    if sync_playwright is None:
        raise RuntimeError("Playwright is required for Graham Media's rendered careers page")

    source_host = (urlparse(src["URL"]).hostname or "").lower().removeprefix("www.")
    pattern = re.compile(r"/gmg-careers/(20\d{2})/(\d{1,2})/(\d{1,2})/[^/?#]+", re.I)
    post_urls = set()

    with sync_playwright() as p:
        browser = p.chromium.launch(headless=True, args=["--no-sandbox", "--disable-dev-shm-usage"])
        page = browser.new_page(
            user_agent=SESSION.headers.get(
                "User-Agent",
                "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/130 Safari/537.36",
            ),
            viewport={"width": 1365, "height": 1000},
        )
        try:
            page.goto(src["URL"], wait_until="domcontentloaded", timeout=60000)
            page.wait_for_timeout(1500)
            hrefs = page.locator("a[href]").evaluate_all(
                "(nodes) => nodes.map((node) => node.href)"
            )
            for href in hrefs:
                parsed = urlparse(href)
                linked_host = (parsed.hostname or "").lower().removeprefix("www.")
                if linked_host == source_host and pattern.search(parsed.path):
                    post_urls.add(href)

            out = []
            for url in sorted(post_urls):
                match = pattern.search(urlparse(url).path)
                posted = date(int(match.group(1)), int(match.group(2)), int(match.group(3)))
                if posted < CUTOFF:
                    continue
                try:
                    page.goto(url, wait_until="domcontentloaded", timeout=60000)
                    page.wait_for_timeout(500)
                    detail = BeautifulSoup(page.content(), "html.parser")
                    title = next(
                        (
                            clean(heading.get_text(" "))
                            for heading in detail.find_all(["h1", "h2", "h3"])
                            if clean(heading.get_text(" "))
                            and clean(heading.get_text(" ")).lower() not in {
                                "graham media group", "careers", "our careers"
                            }
                        ),
                        "",
                    )
                    if not title:
                        print(
                            f"Graham Media missing title: url={url}, "
                            f"page_url={page.url}, page_title={page.title()!r}, "
                            f"text={clean(detail.get_text(' '))[:180]!r}"
                        )
                        continue
                    main = detail.find("article") or detail.find("main") or detail
                    description = format_description(str(main))
                    description_length = len(strip_html(description))
                    if description_length < 200:
                        continue
                    out.append(
                        Job(
                            hashlib.sha1(url.encode()).hexdigest()[:16],
                            title,
                            src["Company"],
                            description,
                            posted,
                            jobtype(title, description),
                            category(title, description, src["Industry"], src["Company"]),
                            url,
                            src["URL"],
                            src["URL"],
                            "",
                            normalize_work_arrangement(description, description),
                            "",
                            "",
                            infer_country(description, src["Company"], description),
                        )
                    )
                except (ValueError, requests.RequestException) as exc:
                    print(f"Graham Media detail skipped {url}: {exc}")
            print(f"Graham Media rendered careers board: discovered={len(post_urls)} eligible={len(out)}")
            return out
        finally:
            browser.close()


def stingray_jobs(src):
    """Collect jobs linked from Stingray's live open-positions board."""
    response = req("GET", src["URL"])
    soup = BeautifulSoup(response.text, "html.parser")
    origin = urlparse(src["URL"]).netloc.lower()
    job_urls = set()
    for anchor in soup.find_all("a", href=True):
        url = urljoin(src["URL"], anchor["href"])
        parsed = urlparse(url)
        if (
            parsed.netloc.lower() == origin
            and re.fullmatch(r"/job/[^/]+/?", parsed.path, re.I)
        ):
            job_urls.add(url)

    out = []
    for url in sorted(job_urls):
        try:
            page = req("GET", url)
            detail = BeautifulSoup(page.text, "html.parser")
            headings = [clean(h.get_text(" ")) for h in detail.find_all(["h1", "h2", "h3"])]
            title = next(
                (h for h in headings if h and not _generic_job_title(h, src["Company"])
                 and not re.fullmatch(r"(?:department|location|apply(?: now)?|responsibilities|qualifications|requirements|about us)", h, re.I)),
                "",
            )
            if not title and detail.title:
                title = clean(detail.title.get_text(" ")).split(" – ")[0]
            main = detail.find("main") or detail.find("article") or detail
            description = format_description(str(main))
            plain = clean(main.get_text(" "))
            if _generic_job_title(title, src["Company"]):
                # Stingray detail pages can expose only a generic page heading.
                # Recover the position from the posting's own opening sentence.
                title = ""
                for meta in detail.find_all("meta"):
                    meta_title = clean(meta.get("content", ""))
                    if meta.get("property") == "og:title" or meta.get("name") == "twitter:title":
                        candidate = re.split(r"\s+[|–—-]\s+", meta_title)[0]
                        if candidate and not _generic_job_title(candidate, src["Company"]):
                            title = candidate
                            break
                if not title:
                    title_match = re.search(
                        r"(?:we(?:'|’)re looking for|we are looking for|"
                        r"we(?:'|’)re seeking|we are seeking|looking for|seeking)"
                        r"\s+(?:an?\s+|the\s+)?([A-Z][^.!?]{2,100})",
                        plain,
                        re.I,
                    )
                    if title_match:
                        title = re.split(
                            r"\s+(?:to join|to be part|who will|and will|at Stingray)\b",
                            clean(title_match.group(1)),
                            maxsplit=1,
                            flags=re.I,
                        )[0].strip(" ,:-")
                if not title:
                    continue
            if len(strip_html(description)) < 200:
                continue
            location_match = re.search(
                r"Department\s+(.+?)\s+Location\s+(Montreal|New York|Remote\s*\(USA\))(?=\s|$)",
                plain,
                re.I,
            )
            location = clean(location_match.group(2)) if location_match else ""
            country = infer_country(location, src["Company"], description)
            city, state = "", ""
            if location.lower() == "montreal":
                city, state, country = "Montreal", "Quebec", "CA"
            elif location.lower() == "new york":
                city, state, country = "New York", "New York", "US"
            elif location.lower() == "remote (usa)":
                city, state, country = "Remote", "", "US"
            # This URL is included in Stingray's active open-position board.
            # The board does not expose posting dates, so use the crawl date.
            posted = TODAY
            out.append(
                Job(
                    hashlib.sha1(url.encode()).hexdigest()[:16],
                    title,
                    src["Company"],
                    description,
                    posted,
                    jobtype(title, description),
                    category(title, description, src["Industry"], src["Company"]),
                    url,
                    src["URL"],
                    src["URL"],
                    "",
                    normalize_work_arrangement(description, description),
                    city,
                    state,
                    country,
                )
            )
        except (ValueError, requests.RequestException):
            continue
    return out


def npg_adp_cx_rendered(src):
    """Collect NPG openings through ADP's public rendered career-center UI."""
    if sync_playwright is None:
        return []

    out = []
    seen = set()
    start = src["URL"]
    try:
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True)
            page = browser.new_page(viewport={"width": 1365, "height": 900})
            page.goto(start, wait_until="domcontentloaded", timeout=45000)
            page.wait_for_timeout(3500)

            # ADP's CX board does not populate results until Search is submitted.
            search = page.get_by_role("button", name=re.compile(r"^Search$", re.I))
            if search.count():
                search.first.click()
            page.get_by_text(re.compile(r"Search results loaded|jobs found", re.I)).wait_for(timeout=30000)
            page.wait_for_timeout(1000)

            for page_number in range(1, 5):
                # ADP renders one title button per result card; headings in the
                # detail panel are excluded because they have no same-title button.
                headings = page.get_by_role("heading")
                cards = []
                occurrences = {}
                for idx in range(headings.count()):
                    try:
                        title = clean(headings.nth(idx).inner_text(timeout=1000))
                        matches = page.get_by_role("button", name=title, exact=True)
                        if title and matches.count():
                            occurrence = occurrences.get(title, 0)
                            cards.append((title, occurrence))
                            occurrences[title] = occurrence + 1
                    except Exception:
                        continue
                print(f"NPG ADP CX page {page_number}: {len(cards)} result cards")

                for title, occurrence in cards:
                    apply_opened = False
                    try:
                        page.get_by_role("button", name=title, exact=True).nth(occurrence).click(timeout=10000)
                        description_label = page.get_by_text("Job Description:", exact=True)
                        description_label.wait_for(state="visible", timeout=15000)
                        detail_raw = description_label.evaluate(
                            "el => el.closest('.details-main-section').innerText"
                        )
                        detail_text = clean(detail_raw)
                        if len(detail_text) >= 200:
                            apply_button = page.get_by_role("button", name="Apply", exact=True)
                            apply_button.click(timeout=10000)
                            page.wait_for_url(re.compile(r"/auth\?redirectUrl="), timeout=15000)
                            apply_opened = True
                            apply_url = page.url
                            redirect = (parse_qs(urlparse(apply_url).query).get("redirectUrl") or [""])[0]
                            req_match = re.search(r"/legacy/job/(\d+)", redirect)
                            if not req_match:
                                raise ValueError("ADP Apply target did not expose a requisition ID")
                            req_id = req_match.group(1)
                            source_url = urlparse(src["URL"])
                            params = {k: vals[-1] for k, vals in parse_qs(source_url.query).items() if vals}
                            params["__tx_annotation"] = "false"
                            params["reqId"] = req_id
                            detail_url = urlunparse((
                                source_url.scheme, source_url.netloc,
                                "/npgexternalcareers/cx/job-details", "", urlencode(params), ""
                            ))
                        else:
                            continue
                        if req_match and detail_url not in seen and len(detail_text) >= 200:
                            seen.add(detail_url)
                            lines = [clean(x) for x in detail_raw.splitlines() if clean(x)]
                            actual_title = lines[0] if lines else title
                            mloc = re.search(r"(?im)^(.+,\s*(?:United States|Canada))$", detail_raw)
                            loc = clean(mloc.group(1)) if mloc else ""
                            oldjob = load_state().get(detail_url.rstrip("/").lower(), {}).get("job", {})
                            posted = pdate(oldjob.get("date")) or TODAY
                            city, state, country = _split_adp_location(loc)
                            if not country:
                                country = infer_country(loc, src["Company"], detail_text)
                            jt = jobtype(actual_title, detail_text)
                            out.append(Job(
                                req_id, actual_title, src["Company"], detail_text,
                                posted, jt, category(actual_title, detail_text, src["Industry"], src["Company"]),
                                detail_url, src["URL"], detail_url, "",
                                normalize_work_arrangement(detail_text, loc, actual_title),
                                city, state, country,
                            ))
                    except Exception as e:
                        print(f"NPG ADP CX detail skipped ({title[:70]}): {type(e).__name__}")
                    finally:
                        # Opening a job detail uses browser history, with no
                        # in-page Back button in this ADP tenant.
                        try:
                            if apply_opened:
                                page.go_back(wait_until="domcontentloaded", timeout=15000)
                                page.wait_for_timeout(700)
                        except Exception:
                            pass

                if page_number >= 4:
                    break
                next_page = page.get_by_role("button", name=f"Page {page_number + 1}", exact=True)
                if not next_page.count() or not next_page.is_enabled():
                    break
                next_page.click(timeout=10000)
                page.wait_for_timeout(1200)
            browser.close()
    except Exception as e:
        print(f"NPG ADP CX render unavailable: {type(e).__name__}: {clean(str(e))[:160]}")
        return out

    print(f"NPG ADP CX rendered board: {len(out)} detail postings collected")
    return out


def advance_local_adp_cx_rendered(src):
    """Collect Advance Local jobs from ADP's rendered CX board and detail panels."""
    if sync_playwright is None:
        raise RuntimeError("Playwright unavailable for Advance Local ADP CX board")

    out, seen = [], set()
    start = src["URL"]
    try:
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True)
            page = browser.new_page(viewport={"width": 1365, "height": 900})
            page.goto(start, wait_until="domcontentloaded", timeout=45000)
            page.wait_for_timeout(3000)
            search = page.get_by_role("button", name=re.compile(r"^Search$", re.I))
            if search.count():
                search.first.click()
            try:
                page.get_by_text(
                    re.compile(r"Search results loaded|jobs found", re.I)
                ).wait_for(timeout=30000)
            except Exception as marker_exc:
                # ADP tenant boards may render their job cards without the
                # aggregate status string; keep inspecting the visible cards.
                print(
                    "Advance Local ADP CX: search status marker missing; "
                    f"continuing with rendered cards ({type(marker_exc).__name__})"
                )
            page.wait_for_timeout(800)

            test_mode = os.getenv("MJR_TEST_MODE", "false").lower() == "true"
            # A test validates a small sample; production walks the bounded
            # first four pages so the public ADP board remains lightweight.
            page_limit = 1 if test_mode else 4
            card_limit = 2 if test_mode else 30
            for page_number in range(1, page_limit + 1):
                headings = page.get_by_role("heading")
                cards, occurrences = [], {}
                for idx in range(headings.count()):
                    try:
                        title = clean(headings.nth(idx).inner_text(timeout=1000))
                        matches = page.get_by_role("button", name=title, exact=True)
                        if title and matches.count():
                            occurrence = occurrences.get(title, 0)
                            cards.append((title, occurrence))
                            occurrences[title] = occurrence + 1
                    except Exception:
                        continue

                print(f"Advance Local ADP CX page {page_number}: {len(cards)} result cards")
                for title, occurrence in cards[:card_limit]:
                    try:
                        page.get_by_role("button", name=title, exact=True).nth(
                            occurrence
                        ).click(timeout=10000, force=True)
                        panel = page.locator(".details-main-section")
                        panel.wait_for(state="visible", timeout=15000)
                        page.wait_for_function(
                            """(expected) => {
                                const panel = document.querySelector('.details-main-section');
                                return panel?.innerText?.trim().startsWith(expected);
                            }""",
                            arg=title,
                            timeout=10000,
                        )
                        detail_raw = panel.inner_text(timeout=10000)
                        detail_text = clean(detail_raw)
                        if len(detail_text) < 200:
                            continue

                        detail_url = page.url
                        req_id = (parse_qs(urlparse(detail_url).query).get("reqId") or [""])[0]
                        if not req_id:
                            try:
                                page.wait_for_function(
                                    """() => new URL(window.location.href).searchParams.has('reqId')""",
                                    timeout=5000,
                                )
                                detail_url = page.url
                                req_id = (parse_qs(urlparse(detail_url).query).get("reqId") or [""])[0]
                            except Exception:
                                pass

                        lines = [clean(line) for line in detail_raw.splitlines() if clean(line)]
                        code_match = next(
                            (re.search(r"#?([A-Z0-9]+-[0-9]{3,})", line, re.I)
                             for line in lines[:6]
                             if re.search(r"#?([A-Z0-9]+-[0-9]{3,})", line, re.I)),
                            None,
                        )
                        job_code = code_match.group(1).upper() if code_match else req_id
                        identity = req_id or job_code
                        if not identity:
                            raise ValueError("ADP detail panel did not expose a job ID")
                        if identity in seen:
                            continue
                        if not req_id:
                            # Some ADP CX tenants open a valid detail panel
                            # without updating the URL. Keep the job using its
                            # visible posting code and link back to the board.
                            detail_url = start
                        actual_title = re.sub(
                            r"\s+#?[A-Z0-9]+-[0-9]{3,}\s*$", "", lines[0]
                        ) if lines else title
                        if not actual_title:
                            actual_title = title
                        location = next(
                            (line for line in lines[1:12]
                             if re.search(r"(?:Remote|,\s*(?:United States|Canada)|\b[A-Z]{2}\b)", line, re.I)),
                            "",
                        )
                        description = format_description(detail_raw)
                        if len(strip_html(description)) < 200:
                            continue
                        city, state, country = _split_adp_location(location)
                        if not country:
                            country = infer_country(location, src["Company"], detail_raw)
                        saved = load_state().get(
                            detail_url.rstrip("/").lower(), {}
                        ).get("job", {})
                        posted = pdate(saved.get("date")) or TODAY
                        seen.add(identity)
                        out.append(
                            Job(
                                job_code, actual_title, src["Company"], description,
                                posted, jobtype(actual_title, description),
                                category(actual_title, description, src["Industry"], src["Company"]),
                                detail_url, start, detail_url, "",
                                normalize_work_arrangement(description, location, actual_title),
                                city, state, country,
                            )
                        )
                    except Exception as exc:
                        print(
                            f"Advance Local ADP detail skipped ({title[:70]}): "
                            f"{type(exc).__name__}"
                        )
                    finally:
                        try:
                            back = page.get_by_role("button", name="Back", exact=True)
                            if back.count():
                                back.first.click(timeout=5000)
                                page.wait_for_timeout(500)
                        except Exception:
                            pass

                if page_number >= page_limit:
                    break
                next_page = page.get_by_role(
                    "button", name=f"Page {page_number + 1}", exact=True
                )
                if not next_page.count() or not next_page.is_enabled():
                    break
                next_page.click(timeout=10000)
                page.wait_for_timeout(1000)
            browser.close()
    except Exception as exc:
        print(
            f"Advance Local ADP CX rendered board unavailable: "
            f"{type(exc).__name__}: {clean(str(exc))[:160]}"
        )
        return out

    print(f"Advance Local ADP CX rendered: {len(out)} detail postings collected")
    return out


def leighton_media_jobs(src):
    """Collect live roles from Leighton's official open-positions page."""
    url = src["URL"]
    try:
        response = req("GET", url)
    except Exception as exc:
        print(f"Leighton careers request failed: {type(exc).__name__}")
        return []

    soup = BeautifulSoup(response.text, "html.parser")
    # The current HubSpot career page uses a simple-accordion module. Keep
    # support for the older Divi toggle markup while preferring the live DOM.
    toggles = soup.select(".simple-accordion__item") or soup.select(".et_pb_toggle")
    out, seen = [], set()
    state_by_city = {
        "Alexandria": "Minnesota", "St. Cloud": "Minnesota",
        "Winona": "Minnesota", "Fergus Falls": "Minnesota",
        "Perham": "Minnesota", "Detroit Lakes": "Minnesota",
        "Grand Forks": "North Dakota",
    }
    for toggle in toggles:
        title_node = (
            toggle.select_one(".simple-accordion__title button")
            or toggle.select_one(".et_pb_toggle_title")
            or toggle.find(["h2", "h3", "h4", "h5"])
        )
        body_node = (
            toggle.select_one(".simple-accordion__content")
            or toggle.select_one(".et_pb_toggle_content")
        )
        if not title_node or not body_node:
            continue
        title = clean(title_node.get_text(" "))
        if not title or title.lower() in {"open positions", "careers", "jobs"}:
            continue

        location_node = toggle.find_parent(class_="sa-item")
        if location_node:
            location_node = location_node.select_one(".simple-accordion__intro h3")
        if not location_node:
            location_node = toggle.find_previous(["h2", "h3"])
        location = clean(location_node.get_text(" ")) if location_node else ""
        if location.lower() in {"careers", "open positions", "career opportunities"}:
            location = ""
        if "no open positions available" in clean(toggle.get_text(" ")).lower():
            continue
        raw_description = body_node.decode_contents()
        description = format_description(raw_description)
        plain_description = clean(BeautifulSoup(raw_description, "html.parser").get_text(" "))
        if len(plain_description) < 180:
            continue

        apply_url = url
        for link in body_node.find_all("a", href=True):
            label = clean(link.get_text(" ")).lower()
            if label in {"apply now", "apply", "submit application"}:
                apply_url = urljoin(url, link["href"])
                break
        city = location if location in state_by_city else ""
        state = state_by_city.get(city, "")
        identity = f"{src['Company']}|{city}|{title}"
        job_id = hashlib.sha1(identity.lower().encode()).hexdigest()[:16]
        canonical = f"{url.split('#', 1)[0]}#{quote((city + '-' + title).lower().replace(' ', '-'))}"
        if job_id in seen:
            continue
        seen.add(job_id)
        out.append(Job(
            job_id, title, src["Company"], description, TODAY,
            jobtype(title, plain_description),
            category(title, description, src["Industry"], src["Company"]),
            canonical, url, apply_url, "",
            normalize_work_arrangement(description, city, title),
            city, state, "United States",
        ))
    print(f"Leighton official open positions: {len(out)} current roles")
    return out


def pamal_broadcasting_jobs(src):
    """Collect concrete openings explicitly marked POSITION AVAILABLE."""
    url = src["URL"]
    try:
        response = req("GET", url)
    except Exception as exc:
        print(f"Pamal careers request failed: {type(exc).__name__}")
        return []

    soup = BeautifulSoup(response.text, "html.parser")
    out, seen = [], set()
    for card in soup.select("li.c-pod"):
        title_node = card.select_one(".c-pod__title")
        desc_node = card.select_one(".c-pod__description")
        if not title_node or not desc_node:
            continue
        title = clean(title_node.get_text(" "))
        raw = desc_node.get_text("\n", strip=True)
        if not title or not re.search(r"\bPOSITION AVAILABLE\s*:", raw, re.I):
            continue
        plain = clean(raw)
        if len(plain) < 100:
            continue
        location_match = re.search(r"\bLOCATION\s*:\s*([^\n]+)", raw, re.I)
        location = clean(location_match.group(1)) if location_match else ""
        city = location.split("/")[0].strip().rsplit(",", 1)[0].strip() if location else ""
        state_match = re.search(r"\b(?:NY|New York)\b", location, re.I)
        state = "New York" if state_match else ""
        description = format_description(desc_node.decode_contents())
        identity = f"{src['Company']}|{location}|{title}"
        job_id = hashlib.sha1(identity.lower().encode()).hexdigest()[:16]
        if job_id in seen:
            continue
        seen.add(job_id)
        canonical = f"{url.split('#', 1)[0]}#{quote((title + '-' + location).lower().replace(' ', '-'))}"
        out.append(Job(
            job_id, title, src["Company"], description, TODAY,
            jobtype(title, plain),
            category(title, description, src["Industry"], src["Company"]),
            canonical, url, url, "",
            normalize_work_arrangement(description, location, title),
            city, state, "United States",
        ))
    print(f"Pamal official careers page: {len(out)} explicit openings")
    return out


def pattison_media_jobs(src):
    """Collect Pattison postings currently listed with future application deadlines."""
    url = src["URL"]
    try:
        response = req("GET", url)
    except Exception as exc:
        print(f"Pattison careers request failed: {type(exc).__name__}")
        return []

    soup = BeautifulSoup(response.text, "html.parser")
    out, seen = [], set()
    for card in soup.select(".w-dyn-item"):
        link = card.select_one('a[href*="/careers/"]')
        if not link:
            continue
        title_node = card.select_one("h3")
        deadline_node = card.select_one(".tagline.red")
        if not title_node or not deadline_node:
            continue
        title = clean(title_node.get_text(" "))
        try:
            deadline = dtparser.parse(clean(deadline_node.get_text(" ")), fuzzy=True).date()
        except Exception:
            continue
        if not title or deadline < TODAY:
            continue

        detail_url = urljoin(url, link.get("href", ""))
        try:
            detail_response = req("GET", detail_url)
        except Exception as exc:
            print(f"Pattison posting detail failed for {title}: {type(exc).__name__}")
            continue
        detail = BeautifulSoup(detail_response.text, "html.parser")
        body = detail.select_one(".w-richtext")
        if not body:
            continue
        body_text = clean(body.get_text(" "))
        if len(body_text) < 180 or re.search(r"no longer accepting applications|page not found", body_text, re.I):
            continue
        description = format_description(body.decode_contents())
        location_nodes = card.select('[fs-cmsfilter-field="type"]')
        location = ", ".join(clean(n.get_text(" ")) for n in location_nodes if clean(n.get_text(" ")))
        city = clean(location_nodes[0].get_text(" ")) if location_nodes else ""
        region = clean(location_nodes[1].get_text(" ")) if len(location_nodes) > 1 else ""
        country = "Canada"
        identity = f"{src['Company']}|{detail_url}"
        job_id = hashlib.sha1(identity.lower().encode()).hexdigest()[:16]
        if job_id in seen:
            continue
        seen.add(job_id)
        apply_url = detail_url
        apply_link = body.find("a", href=True)
        if apply_link:
            apply_url = urljoin(detail_url, apply_link["href"])
        out.append(Job(
            job_id, title, src["Company"], description, TODAY,
            jobtype(title, body_text),
            category(title, description, src["Industry"], src["Company"]),
            detail_url, url, apply_url, "",
            normalize_work_arrangement(description, location, title),
            city, region, country, deadline,
        ))
    print(f"Pattison official careers page: {len(out)} open listings")
    return out


def stephens_media_group_jobs(src):
    """Read concrete SMG job ads while excluding its recurring-role boilerplate."""
    url = src["URL"]
    try:
        response = req("GET", url)
    except Exception as exc:
        print(f"Stephens careers request failed: {type(exc).__name__}")
        return []
    soup = BeautifulSoup(response.text, "html.parser")
    content = soup.select_one(".entry-content")
    if not content:
        return []

    heading = next((p for p in content.find_all("p")
                    if clean(p.get_text(" ")).lower() == "account executive"), None)
    if not heading:
        return []
    pieces = []
    for node in heading.find_all_next():
        if node is heading:
            continue
        if node.name == "p" and clean(node.get_text(" ")).lower() == "programming":
            break
        if node.name == "p" and "====" in clean(node.get_text(" ")):
            break
        if node.parent is content or content in node.parents:
            if node.name in {"p", "ul", "ol", "div"} and node not in pieces:
                pieces.append(node)
    # Keep only top-level blocks to avoid duplicating nested list contents.
    blocks = [node for node in pieces if not any(parent in pieces for parent in node.parents)]
    if not blocks:
        return []
    html_body = "".join(str(node) for node in blocks)
    text_body = clean(BeautifulSoup(html_body, "html.parser").get_text(" "))
    if len(text_body) < 300 or not re.search(r"mailto:", html_body, re.I):
        return []
    description = format_description(html_body)
    title = "Account Executive"
    identity = f"{src['Company']}|{title}|{url}"
    job_id = hashlib.sha1(identity.lower().encode()).hexdigest()[:16]
    apply = next((urljoin(url, a["href"]) for a in BeautifulSoup(html_body, "html.parser").find_all("a", href=True)
                  if a["href"].lower().startswith("mailto:")), url)
    job = Job(
        job_id, title, src["Company"], description, TODAY, jobtype(title, text_body),
        category(title, description, src["Industry"], src["Company"]),
        f"{url.split('#', 1)[0]}#account-executive", url, apply, "",
        normalize_work_arrangement(description, "", title), "", "", "United States",
    )
    print("Stephens Media Group official careers page: 1 concrete Account Executive listing")
    return [job]


def lotus_careers_jobs(src):
    """Collect Lotus career articles with explicit posting and close dates."""
    url = src["URL"]
    try:
        response = req("GET", url)
    except Exception as exc:
        print(f"Lotus careers request failed: {type(exc).__name__}")
        return []
    soup = BeautifulSoup(response.text, "html.parser")
    out, seen = [], set()
    for card in soup.select("article.ee-post"):
        title_link = card.select_one("a.ee-post__title[href]")
        date_node = card.select_one(".ee-post__meta--date")
        if not title_link or not date_node:
            continue
        title = clean(title_link.get_text(" "))
        posted = pdate(clean(date_node.get_text(" ")).replace("Posted on", ""))
        if not title or not posted or posted < CUTOFF:
            continue
        detail_url = urljoin(url, title_link["href"])
        if detail_url in seen:
            continue
        try:
            detail_response = req("GET", detail_url)
        except Exception as exc:
            print(f"Lotus job detail failed for {title}: {type(exc).__name__}")
            continue
        detail = BeautifulSoup(detail_response.text, "html.parser")
        body = detail.select_one(".elementor-widget-theme-post-content .elementor-widget-container")
        if not body:
            continue
        text_body = clean(body.get_text(" "))
        deadline_match = re.search(r"\bCLOSE\s+DATE\s*:\s*([A-Za-z]+\s+\d{1,2},?\s+20\d{2})", text_body, re.I)
        if not deadline_match:
            continue
        try:
            deadline = dtparser.parse(deadline_match.group(1), fuzzy=True).date()
        except Exception:
            continue
        if deadline < TODAY or len(text_body) < 180:
            continue
        location_para = next((p for p in body.find_all("p")
                              if re.match(r"\s*LOCATION\s*:", p.get_text(" "), re.I)), None)
        location_match = re.search(r"\bLOCATION\s*:\s*(.+)", location_para.get_text(" ") if location_para else "", re.I)
        location = clean(location_match.group(1)) if location_match else ""
        city = ""
        state = ""
        if location:
            pieces = [clean(x) for x in location.split(",")]
            city = pieces[0]
            if len(pieces) > 1:
                state = pieces[1]
        description = format_description(body.decode_contents())
        apply_link = body.find("a", href=True)
        apply_url = urljoin(detail_url, apply_link["href"]) if apply_link else detail_url
        identity = f"{src['Company']}|{detail_url}"
        job_id = hashlib.sha1(identity.lower().encode()).hexdigest()[:16]
        seen.add(detail_url)
        out.append(Job(
            job_id, title, src["Company"], description, posted,
            jobtype(title, text_body),
            category(title, description, src["Industry"], src["Company"]),
            detail_url, url, apply_url, "",
            normalize_work_arrangement(description, location, title),
            city, state, "United States", deadline,
        ))
    print(f"Lotus official careers page: {len(out)} open postings")
    return out


def tbn_careers_jobs(src):
    """Collect current TBN careers listings, rendering detail pages as needed."""
    url = src["URL"]
    try:
        response = req("GET", url)
    except Exception as exc:
        print(f"TBN careers request failed: {type(exc).__name__}")
        return []
    soup = BeautifulSoup(response.text, "html.parser")
    listings, seen = [], set()
    for link in soup.select('a[href*="/careers/"]'):
        detail_url = urljoin(url, link.get("href", "")).split("#", 1)[0]
        title = clean(link.get_text(" "))
        if not title or urlparse(detail_url).path.rstrip("/") == urlparse(url).path.rstrip("/"):
            continue
        if not re.search(r"/careers/(?:[a-z]{2}/)?[^/]+/[^/]+$", urlparse(detail_url).path, re.I):
            continue
        if detail_url in seen:
            continue
        seen.add(detail_url)
        listings.append((title, detail_url))

    rendered = {}
    browser_needed = []
    for title, detail_url in listings:
        try:
            detail_response = req("GET", detail_url)
            detail_html = detail_response.text
            if len(detail_html) < 1000 or "Access Denied" in detail_html[:3000]:
                browser_needed.append((title, detail_url))
                continue
        except Exception:
            browser_needed.append((title, detail_url))
            continue
        rendered[detail_url] = detail_html

    if browser_needed and sync_playwright:
        try:
            with sync_playwright() as p:
                browser = p.chromium.launch(headless=True)
                page = browser.new_page()
                for title, detail_url in browser_needed:
                    try:
                        page.goto(detail_url, wait_until="domcontentloaded", timeout=25000)
                        page.locator("body").wait_for(state="visible", timeout=10000)
                        rendered[detail_url] = page.content()
                    except Exception as exc:
                        print(f"TBN rendered detail failed for {title}: {type(exc).__name__}")
                try:
                    api_payload = {"skip": 0, "take": 100, "filtersForQuery": {"distanceFrom": 0, "workEnvironments": [], "positionTypes": [], "educationLevels": [], "categories": [], "travelTypes": [], "shiftTypes": [], "otherFilters": [], "keywordSearchText": "", "location": "", "sortOption": ""}}
                    api_text = page_obj.evaluate("""async ({api,payload}) => { const r = await fetch(api, {method:'POST', headers:{'content-type':'application/json'}, body:JSON.stringify(payload)}); return await r.text(); }""", {"api": "https://portal-applicant-tracking.us-cent.paycomonline.net/api/ats/job-posting-previews/search", "payload": api_payload})
                    api_data = json.loads(api_text)
                    previews = api_data.get("jobPostingPreviews") or []
                    print(f"Paycom portal API returned {len(previews)} previews")
                    for item in previews:
                        jid = clean(str(item.get("jobId") or item.get("id") or item.get("jobCode") or item.get("requisitionId") or ""))
                        if jid:
                            details.add(f"{origin}/v4/ats/web.php/portal/{clientkey}/jobs/{jid}")
                except Exception as api_exc:
                    print(f"Paycom portal API error: {type(api_exc).__name__}: {api_exc}")
                browser.close()
        except Exception as exc:
            print(f"TBN rendered detail collector unavailable: {type(exc).__name__}")

    out = []
    for title, detail_url in listings:
        detail_html = rendered.get(detail_url)
        if not detail_html:
            continue
        detail = BeautifulSoup(detail_html, "html.parser")
        page_text = clean(detail.get_text(" "))
        date_value = ""
        for selector in ("time[datetime]", "time", ".field--name-field-date", ".submitted"):
            node = detail.select_one(selector)
            if node:
                date_value = clean(node.get("datetime") or node.get_text(" "))
                if date_value:
                    break
        if not date_value:
            date_match = re.search(r"\b(?:January|February|March|April|May|June|July|August|September|October|November|December)\s+\d{1,2},\s+20\d{2}\b", page_text, re.I)
            date_value = date_match.group(0) if date_match else ""
        posted = pdate(date_value)
        if not posted or posted < CUTOFF:
            continue
        heading = detail.find("h1") or detail.find("h2")
        canonical_title = clean(heading.get_text(" ")) if heading else title
        body = detail.select_one(".field--name-body, .node__content, article")
        description_text = clean(body.get_text(" ")) if body else page_text
        if len(description_text) < 180:
            continue
        description = format_description(body.decode_contents() if body else detail_html)
        apply_node = next((a for a in detail.find_all("a", href=True)
                           if clean(a.get_text(" ")).lower() in {"apply", "apply now"}), None)
        apply_url = urljoin(detail_url, apply_node["href"]) if apply_node else detail_url
        location = "Remote" if re.search(r"\bremote\b", canonical_title, re.I) else ""
        loc_match = re.search(r"\b((?:Fort Worth|Ft\.? Worth|Dallas|Los Angeles|Nashville),\s*[A-Z]{2})\b", canonical_title, re.I)
        if loc_match:
            location = loc_match.group(1)
        city = location.split(",", 1)[0] if location and "," in location else ("Remote" if location else "")
        state = location.split(",", 1)[1].strip() if location and "," in location else ""
        country = "United States"
        jid = re.search(r"/careers/(?:[a-z]{2}/)?([^/]+)/([^/]+)/?$", urlparse(detail_url).path, re.I)
        job_id = jid.group(2) if jid else hashlib.sha1(detail_url.encode()).hexdigest()[:16]
        out.append(Job(
            job_id, canonical_title, src["Company"], description, posted,
            jobtype(canonical_title, description_text),
            category(canonical_title, description, src["Industry"], src["Company"]),
            detail_url, url, apply_url, "",
            normalize_work_arrangement(description, location, canonical_title),
            city, state, country,
        ))
    print(f"TBN official careers page: listed={len(listings)} current={len(out)}")
    return out


def workable(src):
    """Collect published jobs from Workable's public employer jobs API."""
    parsed = urlparse(src.get("URL", ""))
    parts = [p for p in parsed.path.split("/") if p]
    if not parts:
        raise RuntimeError("Workable account slug not inferable")
    account = parts[0]
    endpoint = f"https://www.workable.com/api/accounts/{account}?details=true"
    payload = req("GET", endpoint, headers={"Accept": "application/json"}).json()
    rows = payload.get("jobs", []) if isinstance(payload, dict) else payload
    if not isinstance(rows, list):
        raise RuntimeError("Workable jobs response has unexpected format")

    out, seen = [], set()
    for row in rows:
        if not isinstance(row, dict):
            continue
        title = clean(row.get("title") or "")
        if not title:
            continue
        posted = pdate(row.get("published_on") or row.get("created_at") or row.get("updated_at"))
        if not posted or posted < CUTOFF:
            continue
        desc = format_description(row.get("description") or row.get("description_html") or "")
        if not desc:
            desc = clean(row.get("description_plain") or "")
        location = row.get("location") or {}
        if isinstance(location, str):
            location_text = clean(location)
            location = {}
        elif isinstance(location, dict):
            location_text = clean(", ".join(str(location.get(k) or "") for k in ("city", "region", "country")))
        else:
            location_text = ""
            location = {}
        locations = row.get("locations") or []
        if not location_text and isinstance(locations, list) and locations:
            location_text = clean(", ".join(
                str(loc.get(k) or "") for loc in locations[:3] if isinstance(loc, dict)
                for k in ("city", "region", "country") if loc.get(k)
            ))
        city = clean(location.get("city") or "")
        state = clean(location.get("region") or location.get("state") or "")
        country = clean(location.get("country") or "")
        url = clean(row.get("url") or row.get("shortlink") or row.get("application_url") or "")
        if url and not url.startswith("http"):
            url = urljoin("https://apply.workable.com/", url)
        if not url:
            shortcode = clean(row.get("shortcode") or row.get("id") or "")
            if shortcode:
                url = f"https://apply.workable.com/{account}/j/{shortcode}/"
        if not url or url in seen:
            continue
        seen.add(url)
        plain = strip_html(desc)
        if len(plain) < 80:
            continue
        out.append(Job(
            hashlib.sha1(url.encode()).hexdigest()[:16],
            title,
            src["Company"],
            desc,
            posted,
            jobtype(title, plain),
            category(title, plain, src.get("Industry", ""), src["Company"]),
            url,
            src["URL"],
            src["URL"],
            "",
            normalize_work_arrangement(plain, location_text),
            city,
            state,
            infer_country(country or location_text, src["Company"], plain),
        ))
    print(f"Workable {src['Company']}: enumerated={len(rows)} current={len(out)}")
    return out


def newscorp_rendered(src):
    """Render News Corp's current job board and parse its active detail pages."""
    if sync_playwright is None:
        raise RuntimeError("Playwright unavailable for News Corp careers board")

    links = []
    with sync_playwright() as p:
        browser = p.chromium.launch(
            headless=True,
            args=["--disable-dev-shm-usage", "--no-sandbox"],
        )
        page = browser.new_page(
            user_agent=("Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
                        "(KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36"),
            viewport={"width": 1440, "height": 1000},
        )
        page.set_default_timeout(12000)
        page.goto(src["URL"], wait_until="domcontentloaded", timeout=45000)
        page.wait_for_selector("a[href*='/job/']", timeout=20000)
        cards = page.locator("a[href*='/job/']")
        test_mode = os.getenv("MJR_TEST_MODE", "false").lower() == "true"
        board_limit = 20 if test_mode else 150
        for _ in range(20):
            for card in cards.all():
                try:
                    href = card.get_attribute("href") or ""
                    label = clean(card.inner_text(timeout=1500))
                    href = urljoin(src["URL"], href)
                    if (
                        urlparse(href).netloc.lower().endswith("newscorp.com")
                        and not any(href == existing[0] for existing in links)
                    ):
                        links.append((href.split("#", 1)[0], label))
                except Exception:
                    continue
            if len(links) >= board_limit:
                break
            more = page.get_by_role("button", name=re.compile(r"load more jobs", re.I))
            if not more.count() or not more.first.is_visible():
                break
            before = len(links)
            more.first.click()
            page.wait_for_timeout(350)
            cards = page.locator("a[href*='/job/']")
            if len(links) <= before:
                break

        detail_limit = 3 if test_mode else 150
        out, seen_ids = [], set()
        for url, label in links[:detail_limit]:
            try:
                page.goto(url, wait_until="domcontentloaded", timeout=45000)
                title_node = page.locator("main h2").first
                if not title_node.count():
                    title_node = page.locator("main h1").first
                title_node.wait_for(state="visible", timeout=15000)
                title = clean(title_node.inner_text(timeout=5000))
                body = clean(page.locator("main").inner_text(timeout=8000))
                job_desc = page.locator(".job-html")
                description_text = clean(job_desc.inner_text(timeout=5000)) if job_desc.count() else body
                if len(description_text) < 200:
                    continue

                location_match = re.search(r"→\s*(.+)$", label)
                location = clean(location_match.group(1)) if location_match else ""
                if not location:
                    lines = [clean(line) for line in body.splitlines() if clean(line)]
                    location = next(
                        (line for line in lines if re.search(
                            r"(?:Virtual,\s*USA|,\s*(?:TX|CA|NY|NJ|AZ|IL|MA|FL|WA|GA|CO|PA|NC|UT|USA|CAN|Canada))$",
                            line,
                            re.I,
                        )),
                        "",
                    )
                city, state, country = _split_adp_location(location)
                if not country:
                    country = infer_country(location or label, src["Company"], body)
                if country not in {"US", "CA"}:
                    continue

                date_match = re.search(
                    r"(?:posted|date posted|posted date)\s*:?\s*"
                    r"([A-Za-z]+\s+\d{1,2},\s+20\d{2}|\d{1,2}/\d{1,2}/20\d{2})",
                    body,
                    re.I,
                )
                saved = load_state().get(url.rstrip("/").lower(), {}).get("job", {})
                posted = pdate(date_match.group(1)) if date_match else (
                    pdate(saved.get("date")) or TODAY
                )
                if not posted or posted < CUTOFF:
                    continue

                job_id = url.rstrip("/").split("/")[-2] or url.rstrip("/").split("/")[-1]
                if job_id in seen_ids:
                    continue
                seen_ids.add(job_id)
                description = format_description(
                    "<p>" + html.escape(description_text) + "</p>"
                )
                out.append(
                    Job(
                        job_id, title, src["Company"], description, posted,
                        jobtype(title, description_text),
                        category(title, description_text, src["Industry"], src["Company"]),
                        url, src["URL"], url, "",
                        normalize_work_arrangement(description_text, location, title),
                        city, state, country,
                    )
                )
            except Exception as exc:
                print(
                    f"News Corp detail skipped ({url.rsplit('/', 1)[-1]}): "
                    f"{type(exc).__name__}"
                )
        browser.close()

    print(f"News Corp rendered: listed={len(links)} current North American={len(out)}")
    return out


def jobvite_rendered(src):
    """Render Jobvite listings and detail pages; current board entries lack dates."""
    if sync_playwright is None:
        raise RuntimeError("Playwright unavailable for Jobvite careers board")

    links = []
    with sync_playwright() as p:
        browser = p.chromium.launch(
            headless=True,
            args=["--disable-dev-shm-usage", "--no-sandbox"],
        )
        page = browser.new_page(
            user_agent=("Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
                        "(KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36"),
            viewport={"width": 1440, "height": 1000},
        )
        page.set_default_timeout(12000)
        page.goto(src["URL"], wait_until="domcontentloaded", timeout=45000)
        page.wait_for_timeout(900)
        cards = page.locator("a[href*='/job/']")
        if not cards.count():
            view_all = page.get_by_role(
                "link", name=re.compile(r"view all|open positions", re.I)
            )
            if view_all.count():
                page.goto(
                    view_all.first.get_attribute("href"),
                    wait_until="domcontentloaded",
                    timeout=45000,
                )
                page.wait_for_timeout(900)
                cards = page.locator("a[href*='/job/']")
        seen_urls = set()
        for card in cards.all():
            try:
                url = card.get_attribute("href") or ""
                label = clean(card.inner_text(timeout=2000))
                url = urljoin(src["URL"], url)
                if "jobs.jobvite.com" in urlparse(url).netloc.lower() and url not in seen_urls:
                    seen_urls.add(url.split("#", 1)[0])
                    links.append((url.split("#", 1)[0], label))
            except Exception:
                continue

        test_mode = os.getenv("MJR_TEST_MODE", "false").lower() == "true"
        detail_limit = 3 if test_mode else 300
        out, seen_ids = [], set()
        for url, label in links[:detail_limit]:
            try:
                page.goto(url, wait_until="domcontentloaded", timeout=45000)
                heading = page.locator("h1").first
                heading.wait_for(state="visible", timeout=15000)
                title = clean(heading.inner_text(timeout=5000))
                body_raw = page.locator("body").inner_text(timeout=8000)
                body = clean(body_raw)
                lines = [clean(line) for line in body_raw.splitlines() if clean(line)]

                location = ""
                try:
                    title_index = lines.index(title)
                except ValueError:
                    title_index = 0
                for line in lines[title_index + 1:title_index + 6]:
                    if "•" in line:
                        location = clean(line.split("•")[-1])
                        break
                    if re.search(r",\s*(?:[A-Za-z]{2}|[A-Za-z ]{3,})$", line):
                        location = line
                        break

                try:
                    desc_index = next(
                        idx for idx, line in enumerate(lines)
                        if line.casefold() == "description"
                    )
                except StopIteration:
                    continue
                end_index = next(
                    (idx for idx in range(desc_index + 1, len(lines))
                     if lines[idx].casefold() in {
                         "apply later", "back to current openings", "← back to current openings"
                     }),
                    len(lines),
                )
                description_text = clean(" ".join(lines[desc_index + 1:end_index]))
                if len(description_text) < 200:
                    continue
                if _generic_job_title(title, src["Company"]):
                    # Card text is linked to this exact detail URL. Only use
                    # plausible role labels, then fall back to job-level headings.
                    title = _clean_import_title(title, src["Company"], page.content())
                    if _generic_job_title(title, src["Company"]) and (
                        3 <= len(label) <= 120
                        and not _generic_job_title(label, src["Company"])
                        and not re.fullmatch(r"apply(?: now)?|learn more|view (?:job|details)|read more", label, re.I)
                    ):
                        title = label
                    if _generic_job_title(title, src["Company"]):
                        title = _clean_import_title(title, src["Company"], description_text)

                date_match = re.search(
                    r"(?:posted|date posted|posted date)\s*:?\s*"
                    r"([A-Za-z]+\s+\d{1,2},\s+20\d{2}|\d{1,2}/\d{1,2}/20\d{2})",
                    body,
                    re.I,
                )
                saved = load_state().get(url.rstrip("/").lower(), {}).get("job", {})
                posted = pdate(date_match.group(1)) if date_match else (
                    pdate(saved.get("date")) or TODAY
                )
                if not posted or posted < CUTOFF:
                    continue

                city, state, country = _split_adp_location(location)
                if not country:
                    country = infer_country(location or label, src["Company"], body)
                if country not in {"US", "CA"}:
                    continue

                job_id = url.rstrip("/").rsplit("/", 1)[-1]
                if job_id in seen_ids:
                    continue
                seen_ids.add(job_id)
                description = format_description("<p>" + html.escape(description_text) + "</p>")
                out.append(
                    Job(
                        job_id, title, src["Company"], description, posted,
                        jobtype(title, description_text),
                        category(title, description_text, src["Industry"], src["Company"]),
                        url, src["URL"], url, "",
                        normalize_work_arrangement(description_text, location, title),
                        city, state, country,
                    )
                )
            except Exception as exc:
                print(
                    f"Jobvite detail skipped ({url.rsplit('/', 1)[-1]}): "
                    f"{type(exc).__name__}"
                )
        browser.close()

    print(f"Jobvite rendered {src['Company']}: listed={len(links)} current North American={len(out)}")
    return out


def ogilvy_jobs(src):
    """Render Ogilvy's careers widget and detail pages to capture current openings."""
    if sync_playwright is None:
        raise RuntimeError("Playwright unavailable for Ogilvy careers widget")

    links = []
    with sync_playwright() as p:
        browser = p.chromium.launch(
            headless=True,
            args=["--disable-dev-shm-usage", "--no-sandbox"],
        )
        page = browser.new_page(
            user_agent=("Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
                        "(KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36"),
            viewport={"width": 1440, "height": 1000},
        )
        page.set_default_timeout(15000)
        page.goto(src["URL"], wait_until="domcontentloaded", timeout=45000)
        cards = page.locator("a[id='jobLink']")
        if not cards.count():
            page.locator("button").filter(has_text="All").first.click()
            page.wait_for_selector("a[id='jobLink']", timeout=20000)
            cards = page.locator("a[id='jobLink']")
        for _ in range(4):
            more = page.get_by_role(
                "button", name=re.compile(r"view more|load more|show more", re.I)
            )
            try:
                if not more.count() or not more.first.is_visible():
                    break
                before = cards.count()
                more.first.click()
                page.wait_for_timeout(700)
                cards = page.locator("a[id='jobLink']")
                if cards.count() <= before:
                    break
            except Exception:
                break

        seen_urls = set()
        for card in cards.all():
            try:
                url = card.get_attribute("href") or ""
                label = clean(card.inner_text(timeout=2000))
                url = urljoin(src["URL"], url)
                if url and re.search(r"/careers/\d+/?$", url) and url not in seen_urls:
                    seen_urls.add(url)
                    links.append((url, label))
            except Exception:
                continue

        test_mode = os.getenv("MJR_TEST_MODE", "false").lower() == "true"
        detail_limit = 3 if test_mode else 30
        out, seen_ids = [], set()
        for url, card_label in links[:detail_limit]:
            try:
                page.goto(url, wait_until="commit", timeout=45000)
                heading = page.locator("main h1").first
                heading.wait_for(state="visible", timeout=20000)
                title = clean(heading.inner_text(timeout=5000)).title()
                body_raw = page.locator("body").inner_text(timeout=8000)
                body = clean(body_raw)
                posted_match = re.search(
                    r"Job Posted Date\s*:\s*(\d{1,2}/\d{1,2}/\d{4})", body, re.I
                )
                if not title or not posted_match:
                    continue
                posted = pdate(posted_match.group(1))
                if not posted or posted < CUTOFF:
                    continue

                role_match = re.search(
                    r"About the Role\s*(.*?)(?:How We[’']ll Support You|Equal Opportunity Employer|$)",
                    body,
                    re.I | re.S,
                )
                role_text = clean(role_match.group(1)) if role_match else ""
                if len(role_text) < 200:
                    continue

                before_date = [
                    clean(line) for line in body_raw[:posted_match.start()].splitlines()
                    if clean(line)
                ]
                location = ""
                for line in reversed(before_date):
                    line = clean(line)
                    if re.search(
                        r"(?:Remote|,\s*(?:United States|Canada)|"
                        r",\s*(?:New York|California|Illinois|Texas|Florida|"
                        r"Massachusetts|Georgia|Colorado|Washington|Oregon|"
                        r"Ontario|Quebec|British Columbia|Alberta|Manitoba))",
                        line,
                        re.I,
                    ):
                        location = line
                        break
                country = infer_country(location or card_label, src["Company"], body)
                if country not in {"US", "CA"}:
                    continue

                job_id = url.rstrip("/").rsplit("/", 1)[-1]
                if job_id in seen_ids:
                    continue
                seen_ids.add(job_id)
                city = ""
                state = ""
                location_match = re.search(
                    r"([A-Za-z .'-]+),\s*([A-Za-z .'-]+)$", location
                )
                if location_match:
                    city = clean(location_match.group(1))
                    state = clean(location_match.group(2))
                description = format_description(
                    "<p>" + html.escape(role_text) + "</p>"
                )
                out.append(
                    Job(
                        job_id, title, src["Company"], description, posted,
                        jobtype(title, role_text),
                        category(title, role_text, src["Industry"], src["Company"]),
                        url, src["URL"], url, "",
                        normalize_work_arrangement(role_text, location, title),
                        city, state, country,
                    )
                )
            except Exception as exc:
                print(
                    f"Ogilvy detail skipped ({url.rsplit('/', 1)[-1]}): "
                    f"{type(exc).__name__}"
                )
        browser.close()

    print(f"Ogilvy rendered careers: listed={len(links)} current North American={len(out)}")
    return out


def generic(src):
    # Strict fallback: only individual pages with an explicit recent posted
    # date and a substantial description.
    r = req("GET", src["URL"])
    soup = BeautifulSoup(r.text, "html.parser")
    links = set()

    generic_patterns = [
        r"/jobs/", r"/job/", r"jobdetail", r"/details/",
        r"opportunitydetail", r"job-details", r"requisitions/",
        r"/offre/", r"/careers/\d+", r"career/JobIntroduction\.action",
        r"/apply/", r"/p/",
    ]

    for a in soup.find_all("a", href=True):
        h = urljoin(src["URL"], a["href"])
        if any(re.search(p, h, re.I) for p in generic_patterns) or _known_ats_url(h):
            links.add(h)

    # Generic company career pages frequently embed the real ATS URLs only in
    # JavaScript/application state. Pull those out too.
    links.update(_candidate_urls_from_text(src["URL"], r.text, generic_patterns))

    # JSON-LD canonical URLs are another reliable discovery path.
    for jp in _jsonld_jobs(soup):
        h = clean(jp.get("url") or jp.get("sameAs") or "")
        if h:
            links.add(urljoin(src["URL"], h))

    out = []

    generic_limit = 20 if os.getenv("MJR_TEST_MODE", "false").lower() == "true" else 1000
    for url in list(links)[:generic_limit]:
        try:
            rr = req("GET", url)
            detail_url = clean(getattr(rr, "url", "") or url)
            parsed_job = _job_from_detail(src, detail_url, rr.text)
            if parsed_job:
                if job_is_fresh(parsed_job):
                    out.append(parsed_job)
                continue
            ss = BeautifulSoup(rr.text, "html.parser")
            txt = clean(ss.get_text(" "))

            h1 = ss.find("h1")
            title = clean(
                h1.get_text(" ")
                if h1
                else (ss.title.get_text(" ") if ss.title else "")
            )

            m = re.search(
                r"(?:posted|date posted|posted date)\s*:?\s*"
                r"([A-Za-z]+\s+\d{1,2},\s+20\d{2}|"
                r"\d{1,2}/\d{1,2}/20\d{2}|"
                r"\d+\s+days?\s+ago)",
                txt,
                re.I,
            )

            pd = pdate(m.group(1)) if m else None
            if not pd or pd < CUTOFF:
                continue

            main = ss.find("main") or ss.find("article") or ss
            desc = clean(main.get_text(" "))

            if len(desc) < 250:
                continue

            out.append(
                Job(
                    hashlib.sha1(url.encode()).hexdigest()[:16],
                    title,
                    src["Company"],
                    desc,
                    pd,
                    jobtype(title, txt),
                    category(
                        title,
                        desc,
                        src["Industry"],
                        src["Company"],
                    ),
                    url,
                    src["URL"],
                    src["URL"],
                    "",
                    normalize_work_arrangement(desc, txt),
                    "",
                    "",
                    infer_country(txt, src["Company"], desc),
                )
            )

        except Exception:
            pass

    return out


def load_state():
    try:
        return json.loads(STATE_FILE.read_text())
    except Exception:
        return {}


def stateful(jobs, industries=None, events=None):
    st = load_state()
    now = {j.url.rstrip("/").lower(): j for j in jobs}
    ret = list(jobs)

    def serialize(j):
        return {
            x: (getattr(j, x).isoformat() if isinstance(getattr(j, x), date) else getattr(j, x))
            for x in j.__dataclass_fields__
        }

    for k, j in now.items():
        st[k] = {"misses": 0, "last_seen": TODAY.isoformat(), "job": serialize(j)}

    for k, r in list(st.items()):
        if k in now:
            continue
        stored = r.get("job", {})
        try:
            x = dict(stored)
            x["date"] = date.fromisoformat(x["date"])
            x["employer_deadline"] = (
                date.fromisoformat(x["employer_deadline"]) if x.get("employer_deadline") else None
            )
            job = Job(**x)
        except (ValueError, TypeError, KeyError):
            del st[k]
            continue

        # Apply the same pre-import rules to retained state even during a
        # targeted crawl; rejected jobs must not survive a one-run miss grace.
        kept, rejected = apply_preimport_rules([job], industries, events)
        # Preserve the existing retention window for cached jobs, including
        # employers with live job boards (fresh enumerations use job_is_fresh).
        if (
            rejected or (TODAY - job.date).days >= retention_days(job.jobtype)
            or job.category not in APPROVED
        ):
            del st[k]
            continue

        unrelated_target = (
            MJR_TARGET_COMPANY_KEYS
            and _company_test_key(stored.get("company", "")) not in MJR_TARGET_COMPANY_KEYS
        )
        if not unrelated_target:
            r["misses"] = int(r.get("misses", 0)) + 1
            if r["misses"] >= 2:
                del st[k]
                continue
            job.country = infer_country(job.city, job.company, job.description)
            retained_location = ", ".join(part for part in [job.city, job.state] if part)
            job.work_arrangement = normalize_work_arrangement(
                job.description, retained_location, job.title
            )
        r["job"] = serialize(job)
        ret.append(job)

    STATE_FILE.write_text(json.dumps(st, indent=2, default=str))
    return ret


def _recover_missing_location(j):
    """Recover only clearly labelled city/state locations; never guess."""
    if clean(j.city):
        return False

    text = strip_html(j.description)
    us_codes = {
        "AL","AK","AZ","AR","CA","CO","CT","DE","FL","GA","HI","ID","IL","IN",
        "IA","KS","KY","LA","ME","MD","MA","MI","MN","MS","MO","MT","NE","NV",
        "NH","NJ","NM","NY","NC","ND","OH","OK","OR","PA","RI","SC","SD","TN",
        "TX","UT","VT","VA","WA","WV","WI","WY","DC",
    }
    ca_codes = {"AB","BC","MB","NB","NL","NS","NT","NU","ON","PE","QC","SK","YT"}
    region_names = {
        "alabama":"AL", "alaska":"AK", "arizona":"AZ", "arkansas":"AR",
        "california":"CA", "colorado":"CO", "connecticut":"CT", "delaware":"DE",
        "florida":"FL", "georgia":"GA", "hawaii":"HI", "idaho":"ID",
        "illinois":"IL", "indiana":"IN", "iowa":"IA", "kansas":"KS",
        "kentucky":"KY", "louisiana":"LA", "maine":"ME", "maryland":"MD",
        "massachusetts":"MA", "michigan":"MI", "minnesota":"MN", "mississippi":"MS",
        "missouri":"MO", "montana":"MT", "nebraska":"NE", "nevada":"NV",
        "new hampshire":"NH", "new jersey":"NJ", "new mexico":"NM", "new york":"NY",
        "north carolina":"NC", "north dakota":"ND", "ohio":"OH", "oklahoma":"OK",
        "oregon":"OR", "pennsylvania":"PA", "rhode island":"RI", "south carolina":"SC",
        "south dakota":"SD", "tennessee":"TN", "texas":"TX", "utah":"UT",
        "vermont":"VT", "virginia":"VA", "washington":"WA", "west virginia":"WV",
        "wisconsin":"WI", "wyoming":"WY", "district of columbia":"DC",
        "alberta":"AB", "british columbia":"BC", "manitoba":"MB", "new brunswick":"NB",
        "newfoundland and labrador":"NL", "nova scotia":"NS", "ontario":"ON",
        "prince edward island":"PE", "quebec":"QC", "saskatchewan":"SK", "yukon":"YT",
    }

    def assign(city, region=""):
        city = clean(city).strip(" -–—,.")
        region = clean(region).strip(" ()").upper()
        if not city or len(city) > 60:
            return False
        if region and region not in us_codes | ca_codes:
            mapped = region_names.get(region.lower())
            if not mapped:
                return False
            region = mapped
        j.city = city
        j.state = region
        j.country = "CA" if region in ca_codes or "canada" in city.lower() else "US"
        return True

    # Stingray exposes a clean Department/Location header without punctuation.
    if clean(j.company).lower() == "stingray":
        m = re.search(
            r"\bLocation\s+(.{2,60}?)(?=\s+(?:At Stingray|Stingray is)\b)",
            text,
            re.I,
        )
        if m:
            value = clean(m.group(1))
            mm = re.match(r"(.+?)\s*\(([A-Z]{2})\)$", value)
            if mm and assign(mm.group(1), mm.group(2)):
                return True
            if value.lower() in {"montreal", "montréal", "western canada"}:
                if assign(value, "QC" if "montreal" in value.lower() else ""):
                    j.country = "CA"
                    return True
            if value.lower() == "new york" and assign(value, "NY"):
                return True

    candidates = [clean(j.title), text[:3200]]
    patterns = [
        r"(?:Job\s+)?Location(?:\(s\))?\s*[:\-]\s*"
        r"([A-Z][A-Za-zÀ-ÿ .'-]{1,60}),\s*([A-Z]{2})(?:\b|,)",
        r"(?:Job\s+)?Location(?:\(s\))?\s*[:\-]\s*"
        r"([A-Z][A-Za-zÀ-ÿ .'-]{1,60}),\s*([A-Z][A-Za-z ]{3,30}?)"
        r"(?=\s+(?:Position|Department|Job Type|Employment|Responsibilities)\b|$)",
        r"(?:based|located|work(?:ing)?|position)\s+in\s+"
        r"([A-Z][A-Za-zÀ-ÿ .'-]{1,60}),\s*([A-Z]{2})\b",
        r"[-–—]\s*([A-Z][A-Za-zÀ-ÿ .'-]{1,60}),?\s+([A-Z]{2})\s*$",
        r"[-–—]\s*([A-Z][A-Za-zÀ-ÿ .'-]{1,60}),\s*([A-Z][A-Za-z ]{3,30})\s*$",
        r"\|\s*([A-Z][A-Za-zÀ-ÿ .'-]{1,60}),\s*([A-Z][A-Za-z ]{3,30}?)"
        r"(?=\s+(?:Part[- ]Time|Full[- ]Time|Temporary|Contract)\b)",
    ]
    for source in candidates:
        for pat in patterns:
            m = re.search(pat, source, re.I)
            if not m:
                continue
            if assign(m.group(1), m.group(2)):
                return True
    return False


def _is_disney_url(url):
    host = (urlparse(clean(url)).hostname or "").lower()
    return host == "disneycareers.com" or host.endswith(".disneycareers.com")


def _normalize_disney_metadata(j):
    """Read job-level TalentBrew fields, never the search brand or page footer."""
    if not _is_disney_url(j.url):
        return False
    header = strip_html(j.description)[:1800]
    location = re.search(
        r"\bJob ID\s+\S+\s+Location\s+(.{2,250}?)\s+Business\s+"
        r"(.{2,160}?)\s+Date posted\b", header, re.I,
    )
    if not location:
        return False
    loc, business = (clean(x) for x in location.groups())
    # A country must be explicitly present to replace an existing location.
    primary_location = loc.split(" / ", 1)[0]
    parts = [clean(x) for x in primary_location.split(",")]
    country = infer_country(primary_location)
    if len(parts) >= 3:
        j.city = ", ".join(parts[:-2])
        j.state = parts[-2]
        j.country = country
    elif len(parts) == 2 and (country not in {"US", "CA"} or re.fullmatch(r"United States(?: of America)?|USA?|Canada|CAN?", parts[-1], re.I)):
        j.city, j.state, j.country = parts[0], "", country
    if business:
        j.company = business
        j.company_website = "https://www.disneycareers.com/"
    return True


def _canonical_requisition_key(j):
    """Collapse alternate slugs that point to the same underlying requisition."""
    company = clean(j.company).lower()
    url = clean(j.url).rstrip("/")
    if _is_disney_url(url) or company in {"espn", "disney / abc"}:
        m = re.search(r"/(\d{8,})(?:[/?#]|$)", url)
        if m:
            return f"disney:{m.group(1)}"
    return f"url:{url.lower()}"


def _clean_lotus_description(title, description):
    """Keep the Lotus/OneCMS article while removing duplicated site chrome."""
    soup = BeautifulSoup(description or "", "html.parser")
    wanted = clean(title).lower()
    start = None
    for node in soup.find_all(["h1", "h2", "h3"]):
        label = clean(node.get_text(" ")).lower()
        if label == wanted or (wanted and wanted in label and label != "blog"):
            start = node
            break
    if start is None:
        return description

    pieces = []
    for node in [start, *list(start.next_siblings)]:
        label = clean(node.get_text(" ") if hasattr(node, "get_text") else str(node)).lower()
        if any(marker in label for marker in (
            "terms of use privacy policy fcc applications",
            "powered by onecms",
            "served by intertech media",
        )):
            break
        pieces.append(str(node))
    cleaned = format_description("".join(pieces))
    return cleaned if len(strip_html(cleaned)) >= 200 else description



def _employer_key(value):
    return re.sub(r"\b(?:incorporated|inc|llc|ltd|corp|corporation)\.?$", "",
                  clean(value).casefold()).strip(" ,.")


def _generic_job_title(title, company):
    title_low = clean(title).casefold().strip(" -|–—")
    employer = clean(company).casefold()
    if not title_low or title_low == employer:
        return True
    if re.fullmatch(
        r"(?:jobs?|careers?|career page|job openings?|career opportunities|"
        r"open positions?|current openings?|job opportunities|job details?|"
        r"open position at .+|employment opportunities)", title_low,
    ):
        return True
    return bool(employer and re.fullmatch(
        re.escape(employer) + r"\s*(?:[-|–—:]\s*)?(?:jobs?|careers?|career page|job openings?|career opportunities)",
        title_low,
    ))


def _clean_import_title(title, company, description=""):
    title = clean(title)
    # Strip generic page chrome, but preserve a real specialty, station or market.
    title, removed_page = re.subn(r"\s*[-|–—:]\s*career page\s*$", "", title, flags=re.I)
    parts = re.split(r"\s+[-|–—]\s+", title)
    if removed_page and len(parts) > 1:
        suffix = _employer_key(parts[-1])
        employer = _employer_key(company)
        if suffix == employer or suffix == employer + " group":
            title = " - ".join(parts[:-1])

    if _generic_job_title(title, company):
        # Recover only explicitly labelled job titles or specific role headings,
        # never a guessed title from a generic employer page or URL slug.
        soup = BeautifulSoup(description or "", "html.parser")
        candidates = []
        for node in soup.select("h1, h2, h3, h4"):
            candidates.append(clean(node.get_text(" ")))
        for node in soup.select("p, li"):
            line = clean(node.get_text(" "))
            match = re.match(r"^(?:job title|position title|job position)\s*:\s*(.{3,120})$", line, re.I)
            if match:
                candidates.insert(0, match.group(1))
        signal = r"\b(?:intern(?:ship)?s?|producer|reporter|anchor|writer|editor|host|announcer|engineer|developer|technician|director|manager|coordinator|assistant|specialist|analyst|executive|associate|photographer|designer|artist|accountant|recruiter|consultant|journalist|operator|personality|officer)\b"
        # On NYPR's Jobvite pages the old parser flattened the individual
        # job title followed by its station/organization into one paragraph.
        # Recover the role only from that specific, observed layout.
        if clean(company).casefold() == "new york public radio":
            first = clean(soup.get_text(" "))
            match = re.match(
                r"^(?:Description\s+)?(.{3,100}?)\s+(?:New York Public Radio|WNYC(?:\s|/)|The WNYC\b)",
                first, re.I,
            )
            if match:
                candidates.insert(0, clean(match.group(1)))
        for candidate in candidates:
            if (
                3 <= len(candidate) <= 120
                and not _generic_job_title(candidate, company)
                and re.search(signal, candidate, re.I)
                and not re.search(r"\b(?:responsibilities|qualifications|requirements|benefits|about us|how to apply)\b", candidate, re.I)
            ):
                return candidate
    return title


def _source_industry_map(sources):
    result = {}
    for row in sources:
        industry = clean(row.get("Industry", ""))
        if industry:
            result[("source", clean(row.get("URL", "")).rstrip("/").casefold())] = industry
            result[("company", _employer_key(row.get("Company", "")))] = industry
    return result


def _import_industry(job, industries):
    # Job-level employer is more precise than a third-party board's industry.
    return industries.get(("company", _employer_key(job.company))) or industries.get(
        ("source", clean(job.source).rstrip("/").casefold()), ""
    )


def _preimport_category(job, industry):
    title = clean(job.title).casefold()
    desc = strip_html(job.description)[:2500].casefold()
    company = clean(job.company).casefold()
    ind = clean(industry).casefold()

    if job.jobtype == "Internship" or re.search(
        r"\b(?:intern|internship|internships|fellowship|trainee program)\b", title
    ):
        return "Internships"

    # Technical systems support is an engineering function even when the
    # system serves the finance office. HRIS itself follows MJR's HR rule.
    if re.search(r"\b(?:finance systems support|financial systems support|data platform engineer|software engineer|software developer|systems engineer|network engineer)\b", title) and not re.search(r"\bhris\b", title):
        return "Engineering"

    # HR/finance at qualifying media employers is kept, even if the title
    # mentions marketing/sales or the description contains those words.
    if re.search(
        r"\b(?:human resources|hris|hr (?:business partner|manager|director|coordinator|specialist|analyst)|"
        r"people operations|people & culture|talent acquisition|recruit(?:er|ing|ment)|"
        r"compensation(?: and benefits)?|benefits (?:manager|specialist|analyst)|"
        r"payroll|accountant|accounting|accounts payable|accounts receivable|"
        r"controllership|controller|finance|financial planning|financial analyst|fp&a|treasury|"
        r"chief financial officer|cfo)\b", title,
    ):
        return "Business Office"

    if re.search(r"\b(?:master control)\b", title):
        return "Television"

    if re.search(
        r"\b(?:news technology coordinator|news technology manager|news technology specialist|"
        r"data platform engineer|broadcast engineer|chief engineer|software engineer|software developer|"
        r"systems engineer|systems administrator|network engineer|network administrator|"
        r"information technology|it support|it technician|it manager|help desk|desktop support|"
        r"cybersecurity|information security|devops|data engineer|cloud engineer|"
        r"transmission engineer|transmitter technician)\b", title,
    ):
        return "Engineering"

    # A sales account executive stays Sales even when selling podcasts or digital.
    if re.search(r"\b(?:account executive|account manager|account coordinator|sales|advertising sales|business development|"
                 r"sponsorship sales|brand activation|activation group|non[- ]traditional revenue|ntr|"
                 r"marketing (?:manager|director|specialist|coordinator|executive)|advertising operations|ad operations)\b", title) and not re.search(
        r"\b(?:salesforce|producer|news anchor|news reporter)\b", title,
    ):
        return "Sales & Marketing"

    if re.search(r"\b(?:cleanup artist|clean[- ]up artist|storyboard artist|"
                 r"animation artist|animator|vfx artist|visual effects artist)\b", title) and (
        ind == "television" or any(x in company for x in ("disney", "animation", "studio", "pixar", "lionsgate", "warner bros"))
        or re.search(r"\b(?:animation|film|motion picture)\b", desc)
    ):
        return "Film Production"

    # Use platform-specific titles and actual job opening, not incidental
    # employer boilerplate. Mixed Radio/TV employers need role-level signals.
    tv_title = re.search(r"\b(?:television|tv|newscast|on[- ]camera|master control)\b", title)
    radio_title = re.search(r"\b(?:radio|board operator|radio personality|air personality|disc jockey)\b", title)
    tv_desc = re.search(r"\b(?:television station|tv station|newscast|on[- ]camera|television news|television production)\b", desc)
    radio_desc = re.search(r"\b(?:radio station|radio news|radio programming|radio network|broadcast radio|audio broadcast)\b", desc)
    platform = ""
    if tv_title and not radio_title:
        platform = "Television"
    elif radio_title and not tv_title:
        platform = "Radio"
    elif ind == "journalism" and not tv_title and not radio_title:
        platform = ""
    elif tv_desc and not radio_desc:
        platform = "Television"
    elif radio_desc and not tv_desc:
        platform = "Radio"
    elif ind in {"radio", "television"}:
        platform = ind.title()
    elif job.category in {"Radio", "Television"}:
        platform = job.category

    if re.search(r"\b(?:traffic (?:anchor|reporter)|news (?:anchor|writer|reporter|producer)|"
                 r"anchor(?:/reporter)?|reporter|meteorologist|photojournalist|multimedia journalist|"
                 r"assignment (?:editor|desk)|producer|technical director|production technician|"
                 r"broadcast operations manager)\b", title):
        # Explicit digital, web, social and podcast production remains digital,
        # not a default on-air job. Preserve existing film/animation categories.
        explicit_digital = re.search(r"\b(?:digital|web|social|podcast|streaming)\b", title)
        if explicit_digital and re.search(r"\b(?:producer|editor)\b", title):
            return "Digital"
        if not explicit_digital and job.category != "Film Production" and not re.search(r"\b(?:effects|vfx|animation|pipeline|lighting)\b", title):
            if platform:
                # On-air traffic should follow TV/radio context, not commercial traffic.
                return platform
            if ind == "journalism" and not re.search(r"\btechnical director\b", title):
                return "Journalism"
            if re.search(r"\btraffic (?:anchor|reporter)\b", title):
                return "Radio"

    # Clear digital and business-office roles must not inherit a station's
    # fallback classification simply because the source is radio/television.
    if re.search(r"\b(?:social media|web editor|web producer|digital content|digital editor|"
                 r"product manager|product owner|ux designer|ui designer)\b", title):
        return "Digital"
    if re.search(r"\b(?:executive assistant|administrative assistant|office manager|"
                 r"legal counsel|attorney|paralegal|traffic coordinator|traffic director|"
                 r"continuity coordinator|accounts payable|accounts receivable)\b", title):
        return "Business Office"

    # Do not allow wrong generic classifications to displace known source
    # categories. A previously unapproved category still needs a valid fallback.
    if job.category in APPROVED:
        return job.category
    return category(job.title, job.description, industry, job.company)


def apply_preimport_rules(jobs, industries=None, events=None):
    industries = industries or {}
    kept, rejected = [], []
    for job in jobs:
        old_title, old_category, old_type = job.title, job.category, job.jobtype
        job.title = _clean_import_title(job.title, job.company, job.description)
        _normalize_disney_metadata(job)
        reason = company_scope_rejection_reason(job)
        if not reason and _generic_job_title(job.title, job.company):
            reason = "Generic career page or employer name, not a verified job title"
        if reason:
            rejected.append((job, reason))
            if events is not None:
                events.append(("preimport_rejected", job, reason))
            continue
        # If the source supplied a generic page title, the old category was
        # inferred from the wrong role. Re-run the classifier on the real title.
        industry = _import_industry(job, industries)
        if _generic_job_title(old_title, job.company) and old_title != job.title:
            job.category = category(job.title, job.description, industry, job.company)
        # Respect structured type except an unambiguous internship title.
        if re.search(r"\b(?:intern|internships?)\b", job.title, re.I):
            job.jobtype = "Internship"
        job.category = _preimport_category(job, industry)
        if events is not None:
            for field, old, new in (
                ("title", old_title, job.title), ("category", old_category, job.category),
                ("jobtype", old_type, job.jobtype),
            ):
                if old != new:
                    events.append(("preimport_" + field + "_corrected", job, f"Changed {old!r} to {new!r}"))
        kept.append(job)
    return kept, rejected


def _third_party_job(job):
    return (
        clean(job.company).casefold() == "rtdna"
        or (urlparse(job.source).hostname or "").casefold().endswith(".rtdna.org")
        or (urlparse(job.url).hostname or "").casefold().endswith(".rtdna.org")
    )


def _prefer_direct_urls(jobs):
    chosen = {}
    for job in jobs:
        key = job.url.rstrip("/").lower()
        prior = chosen.get(key)
        if prior is None or not _third_party_job(job) or _third_party_job(prior):
            chosen[key] = job
    return list(chosen.values())


def _verified_cross_source_duplicates(jobs):
    """Prefer the direct employer only when independently corroborated.

    Same title alone is not enough: separate markets and separate direct
    requisitions must remain in the feed.
    """
    direct = {}
    def key(job):
        if not clean(job.city) or not clean(job.country) or " / " in job.city:
            return None
        city, state, country = job.city, job.state, job.country
        if not state and "," in city:
            city, state, country = _split_adp_location(city)
        if not state:
            return None
        # Normalize a US state name and code to the same value. For other
        # geography, retain the exact source region if there is no mapping.
        if country.upper() == "US":
            norm_city, norm_state, _ = _siriusxm_location_parts(city, state, country)
            city, state = norm_city or city, norm_state or state
        location = (clean(city).casefold(), clean(state).casefold(), clean(country).casefold())
        return (_employer_key(job.company), clean(job.title).casefold(), location)
    for job in jobs:
        if not _third_party_job(job) and key(job):
            direct.setdefault(key(job), []).append(job)
    kept, duplicates = [], []
    for job in jobs:
        candidates = direct.get(key(job), []) if _third_party_job(job) else []
        description = strip_html(job.description).casefold()
        # Require substantial identical or contained description and exactly
        # one matching direct vacancy. Never infer duplicates from title alone.
        matches = []
        if len(description) >= 300:
            for candidate in candidates:
                other = strip_html(candidate.description).casefold()
                if len(other) >= 300 and (description in other or other in description):
                    matches.append(candidate)
        if len(matches) == 1:
            duplicates.append((job, matches[0], "verified direct-employer duplicate"))
        else:
            kept.append(job)
    return kept, duplicates


def finalize_jobs(jobs):
    """Apply feed-wide corrections after fresh and retained jobs are combined."""
    recovered = set()
    arrangement_corrections = []
    for j in jobs:
        j.description = format_description(j.description)
        # Some ATS page titles append the employer and a generic "Career Page"
        # label. Keep the actual role name in the feed and in JBoard.
        j.title = _clean_import_title(j.title, j.company, j.description)
        _normalize_disney_metadata(j)
        if clean(j.company).lower() == "lotus":
            j.description = _clean_lotus_description(j.title, j.description)
        if _recover_missing_location(j):
            recovered.add(j.url)
        location = ", ".join(x for x in [j.city, j.state, j.country] if clean(x))
        old_arrangement = j.work_arrangement
        j.work_arrangement = normalize_work_arrangement(
            j.description,
            location,
            j.title,
            j.work_arrangement,
        )
        if j.work_arrangement != old_arrangement:
            arrangement_corrections.append((j, old_arrangement, j.work_arrangement))

    chosen = {}
    duplicate_warnings = []
    for j in jobs:
        key = _canonical_requisition_key(j)
        old = chosen.get(key)
        if old is None:
            chosen[key] = j
            continue
        # Prefer the clearer/longer source title when one requisition appears
        # under multiple Disney/ESPN slugs.
        keep, drop = (j, old) if len(j.title) > len(old.title) else (old, j)
        chosen[key] = keep
        duplicate_warnings.append((drop, keep, key))

    final, cross_source_duplicates = _verified_cross_source_duplicates(list(chosen.values()))
    duplicate_warnings.extend(cross_source_duplicates)
    kept_urls = {j.url for j in final}
    arrangement_corrections = [
        item for item in arrangement_corrections if item[0].url in kept_urls
    ]
    return final, recovered, duplicate_warnings, arrangement_corrections


def write_quality_report(
    jobs,
    recovered_locations,
    duplicate_warnings,
    arrangement_corrections,
    preimport_events=(),
):
    rows = []

    def add(kind, severity, j, detail):
        rows.append([
            kind,
            severity,
            j.company,
            j.title,
            j.id,
            j.work_arrangement,
            j.city,
            j.state,
            j.url,
            detail,
        ])

    for kind, job, detail in preimport_events:
        add(kind, "info", job, detail)

    for dropped, kept, key in duplicate_warnings:
        add(
            "duplicate_requisition_removed",
            "info",
            dropped,
            f"Kept '{kept.title}' using key {key}",
        )

    for j, old, new in arrangement_corrections:
        add(
            "work_arrangement_corrected",
            "info",
            j,
            f"Changed from {old} to {new} using explicit job-level wording",
        )

    generic_paths = {
        "", "/", "/jobs", "/jobs/", "/careers", "/careers/",
        "/job-openings", "/job-openings/",
    }
    for j in jobs:
        desc = j.description or ""
        plain = strip_html(desc)
        structural = len(re.findall(r"<(?:p|li|ul|ol|h[2-5]|br)\b", desc, re.I))
        if not clean(j.city):
            add("missing_location", "warning", j, "No reliable city was found")
        elif j.url in recovered_locations:
            add("location_recovered", "info", j, "Recovered from a labelled title/description location")
        if len(plain) > 700 and structural < 2:
            add("block_description", "warning", j, f"Only {structural} structural HTML elements")
        parsed = urlparse(j.url)
        if parsed.path.lower() in generic_paths and not parsed.query:
            add("generic_apply_link", "warning", j, "URL appears to be a general jobs/careers page")
        if not clean(j.url):
            add("missing_apply_link", "error", j, "No application URL")

        title_low = clean(j.title).lower()
        if j.jobtype == "Internship" and j.category != "Internships":
            add("category_conflict", "warning", j, "Internship job is not in Internships")
        elif re.search(r"\bmaster control\b", title_low) and j.category != "Television":
            add("category_conflict", "warning", j, "Master Control should be Television")
        elif (
            (
                re.search(r"\b(?:software|infrastructure|cybersecurity|developer|engineer)\b", title_low)
                or re.search(
                    r"\b(?:systems?|network)\s+(?:engineer|administrator|analyst|developer|specialist)\b",
                    title_low,
                )
            )
            and not re.search(r"\b(?:sales|account executive)\b", title_low)
            and not re.search(r"\b(?:facilities systems?|space planner)\b", title_low)
            and j.category != "Internships"
            and j.category != "Engineering"
        ):
            add("category_conflict", "warning", j, "Technical title may belong in Engineering")
        elif (
            re.search(r"\b(?:account executive|sales manager|director of sales|sales director)\b", title_low)
            and j.jobtype != "Internship"
            and j.category != "Sales & Marketing"
            and not re.search(r"\b(?:data platform engineer|software engineer|systems engineer)\b", title_low)
        ):
            add("category_conflict", "warning", j, "Sales title may belong in Sales & Marketing")

    rows.sort(key=lambda x: (x[1], x[0], x[2].lower(), x[3].lower()))
    with QUALITY_FILE.open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow([
            "issue", "severity", "company", "title", "job_id",
            "work_arrangement", "city", "state", "url", "detail",
        ])
        w.writerows(rows)

    counts = {}
    for row in rows:
        counts[row[0]] = counts.get(row[0], 0) + 1
    print(f"Quality report: {len(rows)} flags -> {QUALITY_FILE}")
    for kind, count in sorted(counts.items()):
        print(f"  {kind}: {count}")


def write_xml(jobs):
    root = ET.Element("jobs")

    for j in sorted(
        jobs,
        key=lambda x: (
            x.company.lower(),
            x.title.lower(),
            x.city.lower(),
        ),
    ):
        e = ET.SubElement(root, "job")

        description = j.description
        if j.source == CAREERONESTOP_SOURCE:
            description += (
                '<hr><p><a href="https://www.careeronestop.org/">'
                f'<img src="{CAREERONESTOP_LOGO}" alt="CareerOneStop"></a></p>'
                '<p>Job data provided by CareerOneStop, sponsored by the '
                'U.S. Department of Labor Employment and Training Administration '
                'and produced by the Minnesota Department of Employment and '
                'Economic Development.</p>'
            )

        vals = [
            ("id", j.id),
            ("title", j.title),
            ("company", j.company),
            ("description", description),
            ("date", j.date.isoformat()),
            ("expiration", str(j.expiration)),
            ("jobtype", j.jobtype),
            ("category", j.category),
            ("url", j.url),
            ("source", j.source),
            ("url_verified", TODAY.isoformat()),
            ("company_website", j.company_website),
            ("logo", j.logo),
            # The existing JBoard importer maps its boolean Remote field to
            # work_arrangement. It treats any non-empty XML value as remote,
            # so only genuinely remote jobs may contain a value here.
            ("work_arrangement", "true" if j.work_arrangement == "Remote" else ""),
            # Preserve MJR's three-way classification for audits, future
            # integrations, and any importer that supports Hybrid explicitly.
            ("arrangement_type", j.work_arrangement),
            # Also expose a clearly named boolean field for new importers.
            ("remote", "true" if j.work_arrangement == "Remote" else ""),
        ]

        for t, v in vals:
            ET.SubElement(e, t).text = str(v or "")

        l = ET.SubElement(e, "location")

        for t, v in [
            ("city", j.city),
            ("state", j.state),
            ("country", j.country),
        ]:
            ET.SubElement(l, t).text = v or ""

    ET.indent(root, space="  ")
    ET.ElementTree(root).write(
        OUTFILE,
        encoding="utf-8",
        xml_declaration=True,
    )



# ============================================================
# v29 SALEM iCIMS TARGETED ENUMERATION
# ============================================================

def salem_icims_v29(src):
    """Bounded Salem-specific iCIMS collector.

    Salem's public detail pages are server-rendered, but the default search
    URL does not consistently expose links to requests-based crawlers. Try
    several supported public portal render variants, collect only real
    /jobs/<id>/<slug>/job URLs, then parse those detail pages normally.
    No requisition-ID brute force is used.
    """
    parsed = urlparse(src["URL"])
    base = f"{parsed.scheme}://{parsed.netloc}"

    variants = [
        base + "/jobs/search?ss=1&searchRelation=keyword_all&in_iframe=1",
        base + "/jobs/search?ss=1&searchRelation=keyword_all&mobile=true&needsRedirect=false",
        base + "/jobs/search?ss=1&searchRelation=keyword_all",
        base + "/jobs/search?ss=1&in_iframe=1",
    ]

    queue = list(dict.fromkeys(variants))
    seen_pages = set()
    details = set()

    while queue and len(seen_pages) < 20 and len(details) < 250:
        page = queue.pop(0)
        if page in seen_pages:
            continue
        seen_pages.add(page)
        try:
            r = req("GET", page)
        except Exception:
            continue

        final = str(getattr(r, "url", "") or page)
        host = urlparse(final).netloc.lower()
        raw = html.unescape(r.text or "").replace("\\/", "/")
        soup = BeautifulSoup(raw, "html.parser")

        def add_detail(href):
            if not href:
                return
            u = urljoin(final, href)
            up = urlparse(u)
            if up.netloc.lower() != host:
                return
            if re.search(r"/jobs/\d+/(?:[^/?#]+/)?job(?:[/?#]|$)", u, re.I):
                # Use iframe-rendered detail page because Salem exposes the full
                # job content there, while the wrapper can be mostly noscript.
                q = parse_qs(up.query)
                q["in_iframe"] = ["1"]
                newq = urlencode({k: v[-1] for k, v in q.items()})
                u = urlunparse((up.scheme, up.netloc, up.path, "", newq, ""))
                details.add(u)

        for a in soup.find_all("a", href=True):
            h = a.get("href")
            add_detail(h)
            u = urljoin(final, h)
            up = urlparse(u)
            if up.netloc.lower() != host:
                continue
            label = clean(a.get_text(" ")).lower()
            if "/jobs/search" in up.path.lower() and (
                re.search(r"[?&](pr|page)=\d+", u, re.I)
                or label in {"next", "next page", ">", "»"}
            ):
                if u not in seen_pages and u not in queue:
                    queue.append(u)

        # iCIMS often serializes portal URLs inside script/config objects.
        patterns = [
            r'https?://[^"\'<>\s]+/jobs/\d+/[^"\'<>\s]+/job[^"\'<>\s]*',
            r'/jobs/\d+/[^"\'<>\s]+/job[^"\'<>\s]*',
        ]
        for pat in patterns:
            for m in re.finditer(pat, raw, re.I):
                add_detail(m.group(0).rstrip(".,);"))

    out, seen_ids = [], set()
    for url in sorted(details):
        try:
            rr = req("GET", url)
        except Exception:
            continue
        final = str(getattr(rr, "url", "") or url)
        j = _job_from_detail(src, final, rr.text)
        if not j:
            j = _direct_board_job(src, final, rr.text)
        if not j:
            continue

        # v73 Salem: iCIMS often omits a trustworthy posting date even while
        # the requisition is live. Use the employer date when available;
        # otherwise preserve MJR's original discovery date from state. A newly
        # discovered live job starts its 21-day MJR window today.
        pd = _v18_icims_date(rr.text)
        if not pd:
            try:
                st = load_state()
                key = (getattr(j, "url", "") or final).rstrip("/").lower()
                rec = st.get(key, {})
                saved = (rec.get("job") or {}).get("date")
                if saved:
                    pd = date.fromisoformat(saved)
            except Exception:
                pd = None
        if not pd:
            pd = TODAY
        if pd < CUTOFF:
            continue
        j.date = pd

        if j.id not in seen_ids:
            seen_ids.add(j.id)
            out.append(j)

    return out


# ============================================================
# v30 SALEM RENDERED-BROWSER FALLBACK
# ============================================================



def _icims_effective_source(src):
    """
    Normalize known branded career pages to their underlying iCIMS host.
    """
    company_key = clean(src.get("Company", "")).lower()
    url = src.get("URL", "")

    if company_key == "educational media foundation":
        fixed = dict(src)
        fixed["URL"] = "https://careers-kloveair1.icims.com/jobs/search?ss=1"
        fixed["ATS"] = "iCIMS"
        return fixed

    return src


def _icims_frame_detail_urls(src, max_details=160):
    """
    Generic rendered iCIMS listing discovery.
    Modern iCIMS portals often put actual search results inside an
    in_iframe=1 frame. This follows only IDs/URLs actually present there.
    """
    if sync_playwright is None:
        return []

    src = _icims_effective_source(src)
    parsed = urlparse(src["URL"])
    base = f"{parsed.scheme}://{parsed.netloc}"
    start_url = src["URL"] if "/jobs/search" in parsed.path.lower() else base + "/jobs/search?ss=1"
    detail_urls = set()

    try:
        with sync_playwright() as p:
            browser = p.chromium.launch(
                headless=True,
                args=["--disable-dev-shm-usage", "--no-sandbox"],
            )
            context = browser.new_context(
                user_agent=SESSION.headers.get(
                    "User-Agent",
                    "MJR-Jobs-Feed/1.0 (+https://www.mediajobsreport.com)",
                ),
                viewport={"width": 1440, "height": 1100},
            )
            page = context.new_page()
            page.set_default_timeout(20000)

            _v28_before_request(start_url)
            page.goto(start_url, wait_until="domcontentloaded", timeout=30000)
            try:
                page.wait_for_load_state("networkidle", timeout=12000)
            except Exception:
                pass
            page.wait_for_timeout(1800)

            frames = []
            for frame in page.frames:
                fu = frame.url or ""
                up = urlparse(fu)
                if up.netloc.lower() == parsed.netloc.lower() and "/jobs/search" in up.path.lower():
                    frames.append(frame)

            frames.sort(key=lambda f: ("in_iframe=1" not in (f.url or ""), f.url or ""))

            for frame in frames:
                try:
                    hrefs = frame.eval_on_selector_all(
                        "a[href]", "els => els.map(e => e.href)"
                    )
                except Exception:
                    hrefs = []

                for href in hrefs:
                    if not href:
                        continue
                    up = urlparse(href)
                    if up.netloc.lower() != parsed.netloc.lower():
                        continue
                    if re.search(r"/jobs/\d+/(?:[^/?#]+/)?job(?:[/?#]|$)", href, re.I):
                        q = parse_qs(up.query)
                        q["in_iframe"] = ["1"]
                        nq = urlencode({k: v[-1] for k, v in q.items()})
                        detail_urls.add(
                            urlunparse((up.scheme, up.netloc, up.path, "", nq, ""))
                        )

                try:
                    html = frame.content()
                except Exception:
                    html = ""

                # Direct URLs embedded in markup/scripts.
                for m in re.finditer(
                    r"(?:https?://[^\"'<> ]+)?(/jobs/(\d+)/(?:[^\"'<>/?# ]+/)?job(?:\?[^\"'<> ]*)?)",
                    html,
                    re.I,
                ):
                    href = urljoin(frame.url, m.group(1).replace("&amp;", "&"))
                    up = urlparse(href)
                    if up.netloc.lower() != parsed.netloc.lower():
                        continue
                    q = parse_qs(up.query)
                    q["in_iframe"] = ["1"]
                    nq = urlencode({k: v[-1] for k, v in q.items()})
                    detail_urls.add(
                        urlunparse((up.scheme, up.netloc, up.path, "", nq, ""))
                    )

                # Explicit job IDs present in the rendered results data.
                ids = set(re.findall(r'"jobId"\s*:\s*"?(\d+)"?', html, re.I))
                ids.update(re.findall(r"/jobs/(\d+)/", html, re.I))
                for job_id in ids:
                    detail_urls.add(f"{base}/jobs/{job_id}/job?in_iframe=1")

            browser.close()

    except Exception as e:
        print(f"Generic iCIMS rendered discovery failed for {src['Company']}: {e}")

    return sorted(detail_urls)[:max_details]


def _icims_canonical_apply_url(detail_url, html):
    """
    Return the job-specific Audacy/iCIMS application URL when one is present.
    v73 prefers the actual "Apply for this job online" URL over the wrapper
    detail page so JBoard does not send applicants to a generic iCIMS page.
    """
    soup = BeautifulSoup(html or "", "html.parser")
    host = urlparse(detail_url).netloc.lower()
    m = re.search(r"/jobs/(\d+)/", detail_url, re.I)
    job_id = m.group(1) if m else None

    # Strongest candidate: an explicit apply link for this exact requisition.
    if job_id:
        for a in soup.find_all("a", href=True):
            href = a.get("href") or ""
            label = clean(a.get_text(" ", strip=True)).lower()
            u = urljoin(detail_url, href)
            p = urlparse(u)
            if p.netloc.lower() != host:
                continue
            if not re.search(rf"/jobs/{re.escape(job_id)}/", u, re.I):
                continue
            q = parse_qs(p.query)
            is_apply = (
                q.get("apply", [""])[-1].lower() == "yes"
                or "apply for this job" in label
                or re.search(r"\bapply\b", label)
            )
            if is_apply:
                return u

    # Fallback: exact job detail URL, never a search/intro page.
    candidates = []
    can = soup.find("link", rel=lambda x: x and "canonical" in str(x).lower())
    if can and can.get("href"):
        candidates.append(can.get("href"))
    og = soup.find("meta", attrs={"property": "og:url"})
    if og and og.get("content"):
        candidates.append(og.get("content"))
    candidates.append(detail_url)

    for c in candidates:
        if not c:
            continue
        u = urljoin(detail_url, c)
        p = urlparse(u)
        if p.netloc.lower() != host:
            continue
        if not re.search(r"/jobs/\d+/(?:[^/?#]+/)?job(?:[/?#]|$)", u, re.I):
            continue
        q = parse_qs(p.query)
        q.pop("in_iframe", None)
        nq = urlencode({k: v[-1] for k, v in q.items()})
        return urlunparse((p.scheme, p.netloc, p.path, "", nq, ""))

    return detail_url



def _audacy_direct_icims_urls_v40(src, max_pages=12, max_details=180):
    """
    v44 Audacy enumeration.

    Audacy's search HTML does NOT expose posting dates. It exposes individual
    job links plus requisition IDs such as 2026-8337. Preserve the listing
    order and let the detail-page validator read the actual posting date.
    """
    base = "https://careers-audacy.icims.com"
    ordered = []
    seen = set()
    previous_signature = None

    for page_num in range(max_pages):
        url = (
            f"{base}/jobs/search?"
            f"ss=1&searchRelation=keyword_all&pr={page_num}&in_iframe=1"
        )

        try:
            rr = req("GET", url)
        except Exception as e:
            print(f"Audacy v66 search fetch failed page {page_num}: {e}")
            break

        html = rr.text or ""
        final_url = str(getattr(rr, "url", "") or url)
        soup = BeautifulSoup(html, "html.parser")

        page_urls = []
        page_ids = []

        # Preserve DOM/listing order.
        for a_tag in soup.find_all("a", href=True):
            href = urljoin(final_url, a_tag.get("href") or "")
            m = re.search(r"/jobs/(\d+)/", href, re.I)
            if not m:
                continue
            job_id = m.group(1)
            if job_id in page_ids:
                continue

            up = urlparse(href)
            if up.netloc.lower() != "careers-audacy.icims.com":
                continue

            q = parse_qs(up.query)
            q["in_iframe"] = ["1"]
            nq = urlencode({k: v[-1] for k, v in q.items()})
            normalized = urlunparse(
                (up.scheme, up.netloc, up.path, "", nq, "")
            )
            page_ids.append(job_id)
            page_urls.append(normalized)

        # Fallback if anchors are absent.
        if not page_urls:
            for m in re.finditer(r"/jobs/(\d+)/", html, re.I):
                job_id = m.group(1)
                if job_id in page_ids:
                    continue
                page_ids.append(job_id)
                page_urls.append(
                    f"{base}/jobs/{job_id}/job?in_iframe=1"
                )

        signature = tuple(page_ids)
        print(
            f"Audacy v66 listing page {page_num}: "
            f"{len(page_ids)} ordered job IDs"
        )

        if not page_ids:
            break
        if signature == previous_signature:
            break
        previous_signature = signature

        for job_id, job_url in zip(page_ids, page_urls):
            if job_id in seen:
                continue
            seen.add(job_id)
            ordered.append(job_url)

        if len(ordered) >= max_details:
            break

    print(f"Audacy v66 enumerated {len(ordered)} ordered jobs")
    return ordered[:max_details], len(ordered)


def collect_audacy_v40(src):
    """
    v47 Audacy importer with guaranteed validation logging.

    Collection logic is intentionally unchanged from v46. The only material
    addition is a persistent per-job decision log explaining exactly why each
    enumerated detail page was accepted or rejected.
    """
    urls, enumerated_count = _audacy_direct_icims_urls_v40(src)
    log_lines = [
        "job_id\tdecision\treason\ttitle\tdate\tapply_url\tfinal_url"
    ]

    def log(job_id, decision, reason="", title="", pd="", apply_url="", final_url=""):
        line = "\t".join([
            str(job_id or ""),
            str(decision or ""),
            str(reason or "").replace("\t", " ").replace("\n", " "),
            str(title or "").replace("\t", " ").replace("\n", " "),
            str(pd or ""),
            str(apply_url or "").replace("\t", " "),
            str(final_url or "").replace("\t", " "),
        ])
        log_lines.append(line)

    if not urls:
        log("", "SUMMARY", f"0 URLs enumerated; enumerated_count={enumerated_count}")
        Path("mjr-audacy-validation-v66.txt").write_text(
            "\n".join(log_lines), encoding="utf-8"
        )
        return [], enumerated_count

    out = []
    seen = set()
    detail_fetches = 0
    max_detail_fetches = 110

    def text_meta(soup, names):
        for name in names:
            tag = soup.find("meta", attrs={"name": name})
            if not tag:
                tag = soup.find("meta", attrs={"property": name})
            if tag and tag.get("content"):
                v = clean(tag.get("content"))
                if v:
                    return v
        return ""

    def first_text(soup, selectors):
        for sel in selectors:
            try:
                node = soup.select_one(sel)
            except Exception:
                node = None
            if node:
                v = clean(node.get_text(" ", strip=True))
                if v:
                    return v
        return ""

    def html_from_selectors(soup, selectors):
        for sel in selectors:
            try:
                node = soup.select_one(sel)
            except Exception:
                node = None
            if node:
                for bad in node.find_all(["script", "style", "noscript"]):
                    bad.decompose()
                raw = str(node)
                if clean(node.get_text(" ", strip=True)):
                    return raw
        return ""

    def extract_jsonld_job(soup):
        for script in soup.find_all("script", attrs={"type": "application/ld+json"}):
            raw = script.string or script.get_text(" ", strip=True)
            if not raw:
                continue
            try:
                obj = json.loads(raw)
            except Exception:
                continue

            objs = obj if isinstance(obj, list) else [obj]
            expanded = []
            for item in objs:
                if isinstance(item, dict) and isinstance(item.get("@graph"), list):
                    expanded.extend(item["@graph"])
                else:
                    expanded.append(item)

            for item in expanded:
                if isinstance(item, dict) and item.get("@type") == "JobPosting":
                    return item
        return {}

    def get_location_from_jsonld(j):
        loc = j.get("jobLocation")
        if isinstance(loc, list):
            loc = loc[0] if loc else None
        if isinstance(loc, dict):
            addr = loc.get("address")
            if isinstance(addr, dict):
                parts = [
                    clean(addr.get("addressLocality", "")),
                    clean(addr.get("addressRegion", "")),
                    clean(addr.get("postalCode", "")),
                    clean(addr.get("addressCountry", "")),
                ]
                return ", ".join([p for p in parts if p])
        return ""

    def trusted_detail_date(j, html):
        candidates = []

        jd = j.get("datePosted") if isinstance(j, dict) else None
        if jd:
            candidates.append(jd)

        soup_text = BeautifulSoup(html, "html.parser").get_text(" ", strip=True)
        for pat in [
            r"Posted\s+Date\s*[:\-]?\s*([A-Z][a-z]{2,8}\s+\d{1,2},\s+\d{4})",
            r"Posted\s+Date\s*[:\-]?\s*(\d{1,2}/\d{1,2}/\d{2,4})",
            r"Date\s+Posted\s*[:\-]?\s*(\d{1,2}/\d{1,2}/\d{2,4})",
            r"Posting\s+Date\s*[:\-]?\s*(\d{1,2}/\d{1,2}/\d{2,4})",
        ]:
            m = re.search(pat, soup_text, re.I)
            if m:
                candidates.append(m.group(1))

        for value in candidates:
            try:
                pd = dateparser.parse(str(value), fuzzy=True).date()
            except Exception:
                continue
            if pd >= CUTOFF and pd <= TODAY:
                return pd

        return None

    def audacy_location(soup, j, html):
        # 1. Structured JobPosting location.
        loc = get_location_from_jsonld(j) if isinstance(j, dict) else ""
        if loc:
            return loc

        # 2. iCIMS visible location containers / labels.
        loc = first_text(
            soup,
            [
                ".iCIMS_JobHeader .iCIMS_JobLocation",
                ".iCIMS_JobLocation",
                ".iCIMS_JobHeader .iCIMS_JobHeaderField",
                "[class*='job-location']",
                "[class*='jobLocation']",
                "[class*='JobLocation']",
            ],
        )
        if loc:
            loc = re.sub(
                r"^(?:Location|Job Location|Primary Location)\s*[:\-]?\s*",
                "",
                loc,
                flags=re.I,
            ).strip()
            if loc:
                return loc

        # 3. Parse labeled visible text.
        visible = soup.get_text(" ", strip=True)
        patterns = [
            r"(?:Job\s+Location|Primary\s+Location|Location)\s*[:\-]\s*"
            r"([^|•]{2,120}?)(?=\s+(?:Job\s+ID|ID|Category|Position|Overview|Responsibilities|$))",
            r"(?:Job\s+Location|Primary\s+Location|Location)\s*[:\-]\s*"
            r"([A-Za-z .'-]+,\s*[A-Z]{2})(?:\s|$)",
        ]
        for pat in patterns:
            m = re.search(pat, visible, re.I)
            if m:
                candidate = clean(m.group(1))
                if candidate:
                    return candidate

        # 4. Common JSON/JS fields in iCIMS HTML.
        for pat in [
            r'"(?:jobLocation|location|locationName|primaryLocation)"\s*:\s*"([^"]+)"',
            r"'(?:jobLocation|location|locationName|primaryLocation)'\s*:\s*'([^']+)'",
        ]:
            m = re.search(pat, html, re.I)
            if m:
                candidate = clean(
                    m.group(1)
                    .replace("\\/", "/")
                    .replace("\\u0026", "&")
                )
                if candidate:
                    return candidate

        return ""

    def audacy_city_state_country(location):
        """Map Audacy/iCIMS location text into XML city/state/country."""
        raw = clean(location or "")
        if not raw:
            return "", "", "US"

        # Common Audacy format: IL-Chicago, UNAVAILABLE, 60601, USA
        m = re.match(r"^([A-Z]{2})-([^,]+)", raw, re.I)
        if m:
            return clean(m.group(2)), m.group(1).upper(), "US"

        # Conventional format: Chicago, IL 60601
        m = re.match(
            r"^([^,]+),\s*([A-Z]{2})(?:\s+\d{5}(?:-\d{4})?)?",
            raw,
            re.I,
        )
        if m:
            return clean(m.group(1)), m.group(2).upper(), "US"

        return raw, "", infer_country(raw, "Audacy", "")

    def audacy_job_type(title, description_text):
        """
        Prevent Audacy boilerplate from turning unrelated jobs into internships.
        Internship is title-led; other job types can use the existing classifier.
        """
        t = clean(title).lower()

        internship_title = bool(
            re.search(
                r"\b(intern|internship|internships|student intern|summer intern|"
                r"fall intern|spring intern)\b",
                t,
                re.I,
            )
        )
        if internship_title:
            return "Internship"

        # Run the existing classifier on title plus a reduced opening portion
        # of the description, after removing internship boilerplate sentences.
        desc = clean(description_text or "")
        sentences = re.split(r"(?<=[.!?])\s+", desc)
        cleaned_sentences = []
        for sentence in sentences[:40]:
            low = sentence.lower()
            if (
                "internship" in low
                or re.search(r"\binterns?\b", low)
                or "equal opportunity" in low
                or "reasonable accommodation" in low
            ):
                continue
            cleaned_sentences.append(sentence)

        reduced = " ".join(cleaned_sentences)[:5000]
        jt = jobtype(title, reduced)

        # Hard guard: non-intern titles must never become Internship merely
        # because of description boilerplate.
        if str(jt).strip().lower() == "internship":
            jt = jobtype(title, "")

        return jt

    for detail_url in urls:
        if detail_fetches >= max_detail_fetches:
            log("", "STOP", "detail safety limit reached")
            print("Audacy v66 stopped at detail safety limit")
            break

        requested_id_match = re.search(r"/jobs/(\d+)/", detail_url, re.I)
        requested_id = requested_id_match.group(1) if requested_id_match else None
        if not requested_id:
            log("", "REJECT", "missing job id in enumerated URL", apply_url=detail_url)
            continue

        try:
            rr = req("GET", detail_url)
            detail_fetches += 1
        except Exception as e:
            log(requested_id, "REJECT", f"detail fetch failed: {type(e).__name__}: {e}", apply_url=detail_url)
            continue

        final = str(getattr(rr, "url", "") or detail_url)
        html = rr.text or ""
        if not html:
            log(requested_id, "REJECT", "empty detail HTML", final_url=final)
            continue

        final_id_match = re.search(r"/jobs/(\d+)/", final, re.I)
        final_id = final_id_match.group(1) if final_id_match else None
        if final_id and final_id != requested_id:
            reason = f"redirect id mismatch requested={requested_id} final={final_id}"
            log(requested_id, "REJECT", reason, final_url=final)
            continue

        if (
            f"/jobs/{requested_id}/" not in final
            and f"/jobs/{requested_id}/" not in html
        ):
            log(requested_id, "REJECT", "response is not matching detail page", final_url=final)
            continue

        soup = BeautifulSoup(html, "html.parser")
        j = extract_jsonld_job(soup)

        title = clean(j.get("title", "")) if isinstance(j, dict) else ""
        if not title:
            title = text_meta(soup, ["og:title", "twitter:title"])
        if not title:
            title = first_text(
                soup,
                [
                    "h1",
                    ".iCIMS_Header h1",
                    ".iCIMS_JobHeader h1",
                    ".job-title",
                    "[class*='job-title']",
                    "[class*='jobTitle']",
                ],
            )

        title = re.sub(r"\s+\|\s+Audacy.*$", "", title, flags=re.I).strip()
        title = re.sub(r"\s+-\s+Audacy.*$", "", title, flags=re.I).strip()

        if not title:
            log(requested_id, "REJECT", "blank title after direct parsing", final_url=final)
            continue

        description = ""
        if isinstance(j, dict):
            description = j.get("description") or ""

        description_text = ""
        if description:
            description_text = clean(
                BeautifulSoup(description, "html.parser").get_text(" ", strip=True)
            )

        if not description_text:
            description = html_from_selectors(
                soup,
                [
                    ".iCIMS_JobContent",
                    ".iCIMS_Expandable_Text",
                    ".iCIMS_JobDescription",
                    "[class*='job-description']",
                    "[class*='jobDescription']",
                    "main",
                    "article",
                ],
            )
            description_text = clean(
                BeautifulSoup(description or "", "html.parser").get_text(" ", strip=True)
            )

        if not description_text:
            log(requested_id, "REJECT", "blank description after direct parsing", title=title, final_url=final)
            continue

        location = audacy_location(soup, j, html)
        audacy_city, audacy_state, audacy_country = (
            audacy_city_state_country(location)
        )

        employer_date = trusted_detail_date(j, html)
        mjr_discovery_date = datetime.now(
            ZoneInfo("America/New_York")
        ).date()
        pd = employer_date or mjr_discovery_date

        try:
            live_apply = _icims_canonical_apply_url(final, html)
        except Exception as e:
            log(requested_id, "REJECT", f"canonical apply URL parser failed: {type(e).__name__}: {e}", title=title, pd=pd, final_url=final)
            continue

        live_id_match = re.search(r"/jobs/(\d+)/", live_apply or "", re.I)
        live_id = live_id_match.group(1) if live_id_match else None

        if live_id != requested_id:
            reason = f"apply URL id mismatch requested={requested_id} apply={live_id}"
            log(requested_id, "REJECT", reason, title=title, pd=pd, apply_url=live_apply, final_url=final)
            continue

        job = None
        parser_attempts = []

        try:
            job = _job_from_detail(src, final, html)
        except Exception as e:
            parser_attempts.append(f"_job_from_detail:{type(e).__name__}:{e}")

        if not job:
            try:
                job = _direct_board_job(src, final, html)
            except Exception as e:
                parser_attempts.append(f"_direct_board_job:{type(e).__name__}:{e}")

        if not job:
            # v48: Audacy's stale datePosted prevents the generic parsers from
            # constructing a Job. We already have verified title, description,
            # location and job-specific apply URL, so construct the project's
            # standard Job object directly.
            try:
                loc_for_job = location or ""
                job = Job(
                    requested_id,
                    title,
                    src["Company"],
                    description_text,
                    pd,
                    audacy_job_type(title, description_text),
                    category(
                        title,
                        description_text,
                        src["Industry"],
                        src["Company"],
                    ),
                    live_apply,
                    src["URL"],
                    src["URL"],
                    "",
                    normalize_work_arrangement(
                        description_text,
                        loc_for_job,
                    ),
                    audacy_city,
                    audacy_state,
                    audacy_country,
                    None,
                )
            except Exception as e:
                parser_attempts.append(
                    f"direct_Job:{type(e).__name__}:{e}"
                )
                reason = "could not instantiate standard job object"
                if parser_attempts:
                    reason += " | " + " | ".join(parser_attempts)
                log(
                    requested_id,
                    "REJECT",
                    reason,
                    title=title,
                    pd=pd,
                    apply_url=live_apply,
                    final_url=final,
                )
                continue

        job.title = title
        job.date = pd
        if hasattr(job, "job_type"):
            job.job_type = audacy_job_type(title, description_text)
        if hasattr(job, "jobtype"):
            job.jobtype = audacy_job_type(title, description_text)
        if hasattr(job, "type"):
            job.type = audacy_job_type(title, description_text)

        if hasattr(job, "description"):
            job.description = description
        if hasattr(job, "city"):
            job.city = audacy_city
        if hasattr(job, "state"):
            job.state = audacy_state
        if hasattr(job, "country"):
            job.country = audacy_country
        if hasattr(job, "location") and location:
            job.location = location
        if hasattr(job, "url"):
            job.url = live_apply
        if hasattr(job, "apply_url"):
            job.apply_url = live_apply

        dedupe_key = (requested_id, title.lower())
        if dedupe_key in seen:
            log(requested_id, "REJECT", "duplicate job id/title", title=title, pd=pd, apply_url=live_apply, final_url=final)
            continue

        seen.add(dedupe_key)
        out.append(job)

        source = "employer" if employer_date else "MJR discovery"
        log(
            requested_id,
            "ACCEPT",
            f"date source={source}; location={location}; city={audacy_city}; state={audacy_state}; country={audacy_country}; job_type={audacy_job_type(title, description_text)}",
            title=title,
            pd=pd,
            apply_url=live_apply,
            final_url=final,
        )

    log(
        "",
        "SUMMARY",
        f"enumerated={enumerated_count}; detail_checked={detail_fetches}; accepted={len(out)}"
    )

    Path("mjr-audacy-validation-v66.txt").write_text(
        "\n".join(log_lines),
        encoding="utf-8",
    )

    print(
        f"Audacy v66: {enumerated_count} enumerated, "
        f"{detail_fetches} detail pages checked, "
        f"{len(out)} verified jobs"
    )
    return out, enumerated_count


def collect_icims_rendered_generic(src):
    """
    Return (jobs, enumerated_count). The count lets the audit distinguish
    'enumerated_no_fresh_jobs' from 'zero_or_not_enumerable'.
    """
    src = _icims_effective_source(src)
    urls = _icims_frame_detail_urls(src)
    if not urls:
        return [], 0

    out = []
    seen = set()

    for url in urls:
        try:
            rr = req("GET", url)
        except Exception:
            continue

        final = str(getattr(rr, "url", "") or url)
        html = rr.text or ""

        j = _job_from_detail(src, final, html)
        if not j:
            j = _direct_board_job(src, final, html)
        if not j:
            continue

        pd = _v18_icims_date(html) or getattr(j, "date", None)
        if not pd or pd < CUTOFF:
            continue
        j.date = pd

        live_apply = _icims_canonical_apply_url(final, html)
        if hasattr(j, "url"):
            j.url = live_apply
        if hasattr(j, "apply_url"):
            j.apply_url = live_apply

        if j.id not in seen:
            seen.add(j.id)
            out.append(j)

    print(
        f"Generic iCIMS collector {src['Company']}: "
        f"{len(urls)} enumerated detail URLs, {len(out)} fresh jobs"
    )
    return out, len(urls)

def salem_icims_rendered_v30(src):
    """
    v34 Salem collector: inspect the actual iCIMS results iframe.
    """
    if sync_playwright is None:
        raise RuntimeError("Playwright is not installed")

    parsed = urlparse(src["URL"])
    base = f"{parsed.scheme}://{parsed.netloc}"
    start_url = base + "/jobs/search?ss=1&searchRelation=keyword_all"
    detail_urls = set()
    max_details = 120

    with sync_playwright() as p:
        browser = p.chromium.launch(
            headless=True,
            args=["--disable-dev-shm-usage", "--no-sandbox"],
        )
        context = browser.new_context(
            user_agent=SESSION.headers.get(
                "User-Agent",
                "MJR-Jobs-Feed/1.0 (+https://www.mediajobsreport.com)",
            ),
            viewport={"width": 1440, "height": 1000},
        )
        page = context.new_page()
        page.set_default_timeout(20000)

        _v28_before_request(start_url)
        page.goto(start_url, wait_until="domcontentloaded", timeout=30000)
        try:
            page.wait_for_load_state("networkidle", timeout=12000)
        except Exception:
            pass
        page.wait_for_timeout(1800)

        candidate_frames = []
        for frame in page.frames:
            fu = frame.url or ""
            up = urlparse(fu)
            if (
                up.netloc.lower() == parsed.netloc.lower()
                and "/jobs/search" in up.path.lower()
            ):
                candidate_frames.append(frame)

        print("Salem results frames:", [f.url for f in candidate_frames])

        for frame in candidate_frames:
            try:
                hrefs = frame.eval_on_selector_all(
                    "a[href]",
                    "els => els.map(e => e.href)"
                )
            except Exception:
                hrefs = []

            for href in hrefs:
                if not href:
                    continue
                up = urlparse(href)
                if up.netloc.lower() != parsed.netloc.lower():
                    continue
                if re.search(r"/jobs/\d+/(?:[^/?#]+/)?job(?:[/?#]|$)", href, re.I):
                    q = parse_qs(up.query)
                    q["in_iframe"] = ["1"]
                    newq = urlencode({k: v[-1] for k, v in q.items()})
                    detail_urls.add(
                        urlunparse((up.scheme, up.netloc, up.path, "", newq, ""))
                    )

            try:
                html = frame.content()
            except Exception:
                html = ""

            pattern = r"(?i)(?:https?://[^\\\"'<> ]+)?/jobs/\d+/(?:[^\\\"'<>/?# ]+/)?job(?:\?[^\\\"'<> ]*)?"
            for match in re.findall(pattern, html):
                href = urljoin(frame.url, match.replace("&amp;", "&"))
                up = urlparse(href)
                if up.netloc.lower() != parsed.netloc.lower():
                    continue
                q = parse_qs(up.query)
                q["in_iframe"] = ["1"]
                newq = urlencode({k: v[-1] for k, v in q.items()})
                detail_urls.add(
                    urlunparse((up.scheme, up.netloc, up.path, "", newq, ""))
                )

        print(f"Salem frame-aware collector discovered {len(detail_urls)} detail URLs.")
        browser.close()

    out = []
    seen_ids = set()

    for url in sorted(detail_urls)[:max_details]:
        try:
            rr = req("GET", url)
        except Exception:
            continue

        final = str(getattr(rr, "url", "") or url)
        j = _job_from_detail(src, final, rr.text)
        if not j:
            j = _direct_board_job(src, final, rr.text)
        if not j:
            continue

        # v74 Salem: rendered iCIMS discovery is authoritative for liveness.
        # Salem frequently omits a dependable posting date on otherwise-live
        # detail pages. Prefer the employer date; otherwise preserve MJR's
        # first-discovery date from state, and use TODAY only for a genuinely
        # new live requisition.
        pd = _v18_icims_date(rr.text)
        if not pd:
            try:
                st = load_state()
                key = (getattr(j, "url", "") or final).rstrip("/").lower()
                rec = st.get(key, {})
                saved = (rec.get("job") or {}).get("date")
                if saved:
                    pd = date.fromisoformat(saved)
            except Exception:
                pd = None
        if not pd:
            pd = TODAY
        if pd < CUTOFF:
            continue
        j.date = pd

        if j.id not in seen_ids:
            seen_ids.add(j.id)
            out.append(j)

    print(f"Salem frame-aware collector qualifying jobs: {len(out)}")
    return out






# ============================================================
# v75 SALEM EXPLICIT iCIMS PAGINATION
# ============================================================

def salem_icims_v75(src):
    """Enumerate Salem jobs from explicit public iCIMS result pages.

    Salem's portal does not reliably expose pagination links to the rendered
    wrapper. Probe the documented/public iCIMS ``pr=`` result pages directly,
    extract only requisition IDs/URLs actually present in those result pages,
    then parse those live details. No numeric requisition-ID scanning is used.
    """
    parsed = urlparse(src["URL"])
    base = f"{parsed.scheme}://{parsed.netloc}"
    details = {}
    pages_checked = 0
    empty_after_results = 0
    found_any = False

    # Salem has historically exposed fewer than 100 current jobs. Twenty-four
    # pages is intentionally bounded while leaving ample room for growth.
    for pr in range(0, 24):
        page_urls = [
            f"{base}/jobs/search?ss=1&searchRelation=keyword_all&pr={pr}&in_iframe=1",
            f"{base}/jobs/search?ss=1&searchRelation=keyword_all&pr={pr}&mobile=true&needsRedirect=false",
        ]
        page_ids = set()
        page_urls_found = set()

        for page_url in page_urls:
            try:
                r = req("GET", page_url)
            except Exception:
                continue
            pages_checked += 1
            final = str(getattr(r, "url", "") or page_url)
            raw = html.unescape(r.text or "").replace("\\/", "/")
            soup = BeautifulSoup(raw, "html.parser")

            # Anchor-based canonical paths.
            for a in soup.find_all("a", href=True):
                u = urljoin(final, a.get("href") or "")
                up = urlparse(u)
                if up.netloc.lower() != parsed.netloc.lower():
                    continue
                m = re.search(r"/jobs/(\d+)(?:/([^/?#]+))?/job(?:[/?#]|$)", u, re.I)
                if m:
                    jid = m.group(1)
                    page_ids.add(jid)
                    q = parse_qs(up.query)
                    q["in_iframe"] = ["1"]
                    nq = urlencode({k: v[-1] for k, v in q.items()})
                    page_urls_found.add(urlunparse((up.scheme, up.netloc, up.path, "", nq, "")))

            # iCIMS can serialize job paths or bare IDs into script state.
            for m in re.finditer(r"/jobs/(\d+)(?:/[^\"'<>/?# ]+)?/job(?:[^\"'<> ]*)?", raw, re.I):
                jid = m.group(1)
                page_ids.add(jid)
                u = urljoin(final, m.group(0).replace("&amp;", "&"))
                up = urlparse(u)
                if up.netloc.lower() == parsed.netloc.lower():
                    q = parse_qs(up.query)
                    q["in_iframe"] = ["1"]
                    nq = urlencode({k: v[-1] for k, v in q.items()})
                    page_urls_found.add(urlunparse((up.scheme, up.netloc, up.path, "", nq, "")))

            # Some Salem/iCIMS result payloads expose the requisition ID without
            # a fully formed href. These IDs still came from the listing page.
            page_ids.update(re.findall(r'"(?:jobId|jobID|job_id|id)"\s*:\s*"?(\d{3,8})"?', raw, re.I))

        if page_ids or page_urls_found:
            found_any = True
            empty_after_results = 0
            for u in page_urls_found:
                m = re.search(r"/jobs/(\d+)/", u, re.I)
                if m:
                    details[m.group(1)] = u
            for jid in page_ids:
                details.setdefault(jid, f"{base}/jobs/{jid}/job?in_iframe=1")
        elif found_any:
            empty_after_results += 1
            # Two consecutive empty result pages means we've passed the live set.
            if empty_after_results >= 2:
                break

    print(f"Salem v75 pagination: {pages_checked} result requests, {len(details)} unique requisitions enumerated")

    out = []
    seen_ids = set()
    state = {}
    try:
        state = load_state()
    except Exception:
        state = {}

    for requested_id, url in sorted(details.items(), key=lambda kv: int(kv[0])):
        try:
            rr = req("GET", url)
        except Exception:
            continue
        final = str(getattr(rr, "url", "") or url)
        raw = rr.text or ""

        # Closed/redirected requisitions must not be retained just because their
        # ID appeared in cached/listing markup.
        final_id = re.search(r"/jobs/(\d+)/", final, re.I)
        if final_id and final_id.group(1) != requested_id:
            continue
        low = clean(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True)).lower()
        if any(x in low for x in (
            "job is no longer available", "position is no longer available",
            "job has been filled", "job is no longer open"
        )):
            continue

        j = _job_from_detail(src, final, raw)
        if not j:
            j = _direct_board_job(src, final, raw)
        if not j:
            continue

        # Salem listing presence is authoritative for current liveness. Preserve
        # a reliable employer date where available; otherwise use MJR first-seen.
        pd = _v18_icims_date(raw)
        if not pd:
            candidates = []
            for k in (
                (getattr(j, "url", "") or "").rstrip("/").lower(),
                final.rstrip("/").lower(),
                url.rstrip("/").lower(),
            ):
                if k:
                    candidates.append(k)
            for key in candidates:
                rec = state.get(key, {})
                saved = (rec.get("job") or {}).get("date")
                if saved:
                    try:
                        pd = date.fromisoformat(saved)
                        break
                    except Exception:
                        pass
        if not pd:
            pd = TODAY
        if pd < CUTOFF:
            # A currently enumerated Salem job with an old employer date is still
            # live. Start/retain the MJR visibility window from current discovery
            # rather than silently dropping an open requisition.
            pd = TODAY
        j.date = pd

        live_apply = _icims_canonical_apply_url(final, raw)
        if hasattr(j, "url"):
            j.url = live_apply
        if hasattr(j, "apply_url"):
            j.apply_url = live_apply

        if j.id not in seen_ids:
            seen_ids.add(j.id)
            out.append(j)

    print(f"Salem v75 qualifying live jobs: {len(out)}")
    return out



# ============================================================
# v76 SALEM BROWSER-DRIVEN ENUMERATION
# ============================================================



def _salem_live_detail_job_v77(src, requested_id, final_url, raw, state):
    """Parse a Salem detail page already proven live by v76 browser discovery.

    Salem's iCIMS detail HTML often omits a trustworthy datePosted.  Because
    requested_id came from the live rendered Salem search, do not gate parsing
    on a posting date.  Preserve the first MJR discovery date from state when
    possible; otherwise start the normal MJR lifespan today.
    """
    soup = BeautifulSoup(raw or "", "html.parser")
    txt = clean(soup.get_text(" ", strip=True))
    low = txt.lower()
    if any(x in low for x in (
        "job is no longer available",
        "position is no longer available",
        "job has been filled",
        "job is no longer open",
    )):
        return None

    # Confirm the page is actually the requested Salem requisition.
    page_id = ""
    m = re.search(r"\bID\s*:?\s*(\d{3,8})\b", txt, re.I)
    if m:
        page_id = m.group(1)
    if page_id and page_id != str(requested_id):
        return None

    h1 = soup.find("h1")
    title = clean(h1.get_text(" ") if h1 else "")
    if not title or title.lower() in {"careers", "job search", "search jobs"}:
        return None

    # Require meaningful Salem job content so cookie/error shells are rejected.
    if "overview" not in low and "responsibilities" not in low and len(txt) < 350:
        return None

    # Keep the useful job body while avoiding navigation where possible.
    main = (
        soup.find("main")
        or soup.find(attrs={"class": re.compile(r"(iCIMS_MainWrapper|job.?description|job.?detail|posting)", re.I)})
        or soup
    )
    desc = clean(main.get_text(" ", strip=True))
    if len(desc) < 200:
        desc = txt
    if len(desc) < 200:
        return None

    # Salem exposes Position Type explicitly (e.g. Regular Full-Time).
    pos_type = ""
    for pat in (
        r"Position Type\s*:?\s*(Regular Full[- ]Time|Regular Part[- ]Time|Full[- ]Time|Part[- ]Time|Temporary|Seasonal|Internship|Contract)",
        r"Employment Type\s*:?\s*(Regular Full[- ]Time|Regular Part[- ]Time|Full[- ]Time|Part[- ]Time|Temporary|Seasonal|Internship|Contract)",
    ):
        mm = re.search(pat, txt, re.I)
        if mm:
            pos_type = clean(mm.group(1))
            break

    # Salem location labels commonly look like US-CA-Sacramento.
    loc_raw = ""
    mm = re.search(
        r"Location\s*:?\s*(?:Location\s*)?(US-[A-Z]{2}-[A-Za-z0-9 .'/&()-]+?)(?=\s+(?:Overview|Responsibilities|Qualifications|Options|$))",
        txt, re.I
    )
    if mm:
        loc_raw = clean(mm.group(1))
    if not loc_raw:
        mm = re.search(r"\bUS-([A-Z]{2})-([A-Za-z][A-Za-z0-9 .'/&()-]{1,80})", txt)
        if mm:
            loc_raw = f"US-{mm.group(1)}-{clean(mm.group(2))}"

    city, st = "", ""
    if loc_raw:
        mm = re.match(r"US-([A-Z]{2})-(.+)", loc_raw)
        if mm:
            st = mm.group(1)
            city = clean(mm.group(2).replace("-", " "))
    loc = ", ".join(x for x in (city, st) if x) or loc_raw

    # Prefer an explicit Salem/iCIMS date when it exists, but never require it.
    pd = _v18_icims_date(raw)
    canonical_detail = final_url.split("#", 1)[0]
    live_apply = _icims_canonical_apply_url(canonical_detail, raw)

    if not pd:
        # Exact URL keys first.
        candidate_keys = {
            canonical_detail.rstrip("/").lower(),
            live_apply.rstrip("/").lower(),
        }
        for key in candidate_keys:
            rec = state.get(key, {}) if key else {}
            saved = (rec.get("job") or {}).get("date")
            if saved:
                try:
                    pd = date.fromisoformat(saved)
                    break
                except Exception:
                    pass

    if not pd:
        # Apply URLs can change query strings; recover first-seen by Salem ID.
        rid = str(requested_id)
        for rec in state.values():
            job = (rec or {}).get("job") or {}
            if clean(str(job.get("id") or "")) != rid:
                continue
            saved = job.get("date")
            if saved:
                try:
                    pd = date.fromisoformat(saved)
                    break
                except Exception:
                    pass
    if not pd:
        pd = TODAY

    return Job(
        str(requested_id),
        title,
        src["Company"],
        desc,
        pd,
        jobtype(title, pos_type or txt),
        category(title, desc, src.get("Industry", ""), src["Company"]),
        live_apply,
        src["URL"],
        src["URL"],
        "",
        normalize_work_arrangement(desc, loc or txt),
        city or loc,
        st,
        infer_country(loc or txt, src["Company"], desc),
    )

def salem_icims_v76(src):
    """Enumerate Salem from the live rendered iCIMS portal.

    Unlike v75, this does not assume a ``pr=`` URL contract.  It follows
    pagination/load-more controls the browser actually renders and also mines
    same-host search/network responses for requisition URLs/IDs.  IDs are only
    accepted when observed on Salem's live portal; there is no numeric scanning.
    """
    if sync_playwright is None:
        raise RuntimeError("Playwright is not installed")

    parsed = urlparse(src["URL"])
    base = f"{parsed.scheme}://{parsed.netloc}"
    start_url = base + "/jobs/search?ss=1&searchRelation=keyword_all"
    detail_urls = {}
    network_urls = []
    page_log = []
    max_steps = 30

    def add_candidate(u):
        if not u:
            return
        u = html.unescape(str(u)).replace("\\/", "/")
        up = urlparse(urljoin(base, u))
        if up.netloc.lower() != parsed.netloc.lower():
            return
        m = re.search(r"/jobs/(\d+)(?:/([^/?#]+))?/job(?:[/?#]|$)", up.geturl(), re.I)
        if not m:
            return
        jid = m.group(1)
        q = parse_qs(up.query)
        q["in_iframe"] = ["1"]
        nq = urlencode({k: v[-1] for k, v in q.items()})
        detail_urls[jid] = urlunparse((up.scheme, up.netloc, up.path, "", nq, ""))

    def mine_text(raw, base_url):
        raw = html.unescape(raw or "").replace("\\/", "/")
        for m in re.finditer(r"(?:https?://[^\"'<> ]+)?/jobs/(\d+)(?:/[^\"'<>/?# ]+)?/job(?:\?[^\"'<> ]*)?", raw, re.I):
            add_candidate(urljoin(base_url, m.group(0)))
        # Bare IDs are only accepted when they appear next to explicit iCIMS
        # job/requisition field names in a live search/network payload.
        for jid in re.findall(r'"(?:jobId|jobID|job_id|requisitionId|requisitionID)"\s*:\s*"?(\d{3,8})"?', raw, re.I):
            detail_urls.setdefault(jid, f"{base}/jobs/{jid}/job?in_iframe=1")

    with sync_playwright() as p:
        browser = p.chromium.launch(headless=True, args=["--disable-dev-shm-usage", "--no-sandbox"])
        context = browser.new_context(
            user_agent=SESSION.headers.get("User-Agent", "MJR-Jobs-Feed/1.0 (+https://www.mediajobsreport.com)"),
            viewport={"width": 1440, "height": 1100},
        )
        page = context.new_page()
        page.set_default_timeout(10000)

        def on_response(resp):
            try:
                ru = resp.url or ""
                up = urlparse(ru)
                if up.netloc.lower() != parsed.netloc.lower():
                    return
                if not any(k in ru.lower() for k in ("/jobs", "search", "requisition", "posting")):
                    return
                network_urls.append(ru)
                ct = (resp.headers or {}).get("content-type", "").lower()
                if any(x in ct for x in ("text", "json", "javascript", "html")):
                    try:
                        mine_text(resp.text(), ru)
                    except Exception:
                        pass
            except Exception:
                pass

        page.on("response", on_response)
        _v28_before_request(start_url)
        page.goto(start_url, wait_until="domcontentloaded", timeout=30000)
        try:
            page.wait_for_load_state("networkidle", timeout=12000)
        except Exception:
            pass
        page.wait_for_timeout(1800)

        seen_fingerprints = set()
        for step in range(max_steps):
            page.wait_for_timeout(700)
            try:
                page.evaluate("window.scrollTo(0, document.body.scrollHeight)")
            except Exception:
                pass
            page.wait_for_timeout(500)

            frames = [f for f in page.frames if urlparse(f.url or "").netloc.lower() == parsed.netloc.lower()]
            before = len(detail_urls)
            for frame in frames:
                try:
                    for href in frame.eval_on_selector_all("a[href]", "els => els.map(e => e.href)"):
                        add_candidate(href)
                except Exception:
                    pass
                try:
                    mine_text(frame.content(), frame.url or start_url)
                except Exception:
                    pass

            fingerprint = tuple(sorted(detail_urls))
            page_log.append(f"step={step} frames={len(frames)} jobs={len(detail_urls)} added={len(detail_urls)-before}")
            if fingerprint in seen_fingerprints and step > 0:
                # Still attempt one pagination click below; break only if none exists.
                pass
            seen_fingerprints.add(fingerprint)

            clicked = False
            selectors = [
                'a[rel="next"]',
                'a[aria-label*="next" i]',
                'button[aria-label*="next" i]',
                'a[title*="next" i]',
                'button[title*="next" i]',
                'a:has-text("Next")',
                'button:has-text("Next")',
                'a:has-text("Load More")',
                'button:has-text("Load More")',
                'a:has-text("Show More")',
                'button:has-text("Show More")',
            ]
            # Prefer the innermost search frame, then other same-host frames.
            ordered_frames = sorted(frames, key=lambda f: ("/jobs/search" not in (f.url or "").lower(), -len(f.url or "")))
            for frame in ordered_frames:
                for sel in selectors:
                    try:
                        loc = frame.locator(sel)
                        count = loc.count()
                    except Exception:
                        continue
                    for i in range(min(count, 4)):
                        try:
                            el = loc.nth(i)
                            if not el.is_visible() or not el.is_enabled():
                                continue
                            txt = clean(el.inner_text()) if hasattr(el, "inner_text") else ""
                            href = el.get_attribute("href")
                            if href and href.strip().lower().startswith(("javascript:", "#")):
                                href = None
                            page_log.append(f"click step={step} selector={sel} text={txt!r} href={href!r} frame={frame.url}")
                            el.click(timeout=7000)
                            try:
                                page.wait_for_load_state("networkidle", timeout=7000)
                            except Exception:
                                pass
                            page.wait_for_timeout(1200)
                            clicked = True
                            break
                        except Exception:
                            continue
                    if clicked:
                        break
                if clicked:
                    break

            if not clicked:
                # Some iCIMS portals render numbered paging links without a Next label.
                numbered = []
                for frame in ordered_frames:
                    try:
                        vals = frame.eval_on_selector_all(
                            'a[href]',
                            "els => els.map(e => ({href:e.href, text:(e.innerText||'').trim()}))"
                        )
                    except Exception:
                        vals = []
                    for item in vals:
                        t = (item.get("text") or "").strip()
                        href = item.get("href") or ""
                        if t.isdigit() and 1 <= int(t) <= 100 and "/jobs/search" in href.lower():
                            numbered.append((int(t), href, frame))
                # Navigate to the smallest not-yet-seen explicit result URL.
                used = set(x for x in network_urls if "/jobs/search" in x.lower())
                for _, href, frame in sorted(numbered, key=lambda x: x[0]):
                    if href in used:
                        continue
                    page_log.append(f"navigate numbered href={href}")
                    try:
                        frame.goto(href, wait_until="domcontentloaded", timeout=20000)
                        page.wait_for_timeout(1200)
                        clicked = True
                        break
                    except Exception:
                        continue

            if not clicked:
                break

        # Final harvest after last navigation/click.
        for frame in page.frames:
            if urlparse(frame.url or "").netloc.lower() != parsed.netloc.lower():
                continue
            try:
                mine_text(frame.content(), frame.url or start_url)
                for href in frame.eval_on_selector_all("a[href]", "els => els.map(e => e.href)"):
                    add_candidate(href)
            except Exception:
                pass
        browser.close()

    # Always leave a compact diagnostic in targeted runs.
    if MJR_TEST_COMPANIES:
        diag = Path("mjr-salem-v77-diagnostic.txt")
        diag.write_text(
            "MJR SALEM BROWSER ENUMERATION v77\n"
            + f"start={start_url}\n"
            + f"unique_jobs={len(detail_urls)}\n\n"
            + "=== PAGE LOG ===\n" + "\n".join(page_log[:300])
            + "\n\n=== NETWORK URLS ===\n" + "\n".join(list(dict.fromkeys(network_urls))[:500])
            + "\n\n=== JOB IDS ===\n" + "\n".join(sorted(detail_urls, key=lambda x: int(x)))
            + "\n",
            encoding="utf-8",
        )

    print(f"Salem v77 browser enumeration: {len(detail_urls)} unique requisitions observed")

    out = []
    seen_ids = set()
    state = {}
    try:
        state = load_state()
    except Exception:
        pass

    for requested_id, url in sorted(detail_urls.items(), key=lambda kv: int(kv[0])):
        try:
            rr = req("GET", url)
        except Exception:
            continue
        final = str(getattr(rr, "url", "") or url)
        raw = rr.text or ""
        fid = re.search(r"/jobs/(\d+)/", final, re.I)
        if fid and fid.group(1) != requested_id:
            continue
        low = clean(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True)).lower()
        if any(x in low for x in ("job is no longer available", "position is no longer available", "job has been filled", "job is no longer open")):
            continue

        # v77: this requisition was observed on Salem's live rendered search.
        # Parse it with Salem's non-date-gated detail parser so missing/stale
        # iCIMS datePosted metadata cannot discard an otherwise-live job.
        j = _salem_live_detail_job_v77(src, requested_id, final, raw, state)
        if not j:
            continue

        if j.id not in seen_ids:
            seen_ids.add(j.id)
            out.append(j)

    print(f"Salem v77 qualifying live jobs: {len(out)}")
    return out

def salem_icims_v74(src):
    """v75 Salem collector: explicit pagination first, older fallbacks only on zero."""
    try:
        jobs = salem_icims_v75(src)
        if jobs:
            return jobs
    except Exception as e:
        print(f"Salem v75 pagination collector failed: {e}")
    try:
        jobs = salem_icims_rendered_v30(src)
        if jobs:
            return jobs
    except Exception as e:
        print(f"Salem rendered fallback failed: {e}")
    return salem_icims_v29(src)

def audacy_raw_diagnostic_v41(src):
    """
    Save the raw Audacy iCIMS search response before any browser-side redirect.
    """
    path = Path("mjr-audacy-raw-response.txt")
    lines = ["MJR AUDACY RAW RESPONSE DIAGNOSTIC v41"]

    urls = [
        "https://careers-audacy.icims.com/jobs/search?ss=1&searchRelation=keyword_all&pr=0&in_iframe=1",
        "https://careers-audacy.icims.com/jobs/search?ss=1&searchRelation=keyword_all&in_iframe=1",
        "https://careers-audacy.icims.com/jobs/search?ss=1",
    ]

    for url in urls:
        lines.append("")
        lines.append("=" * 72)
        lines.append(url)
        lines.append("=" * 72)
        try:
            rr = req("GET", url)
            lines.append(f"status={getattr(rr, 'status_code', '?')}")
            lines.append(f"final_url={getattr(rr, 'url', '')}")
            text = rr.text or ""
            lines.append(f"chars={len(text)}")
            lines.append(text[:120000])
        except Exception as e:
            lines.append(f"ERROR {repr(e)}")

    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Audacy raw diagnostic written: {path}")
    return str(path)


def audacy_render_diagnostics_v38(src):
    """
    v39 Audacy diagnostic.
    Tries multiple direct iCIMS entry points and keeps inspecting the page
    even when navigation times out. Captures partial DOM, frames, URLs and
    relevant network activity instead of failing at page.goto().
    """
    diag_path = Path("mjr-audacy-diagnostic.txt")
    html_dir = Path("mjr-audacy-frames")
    html_dir.mkdir(exist_ok=True)
    lines = ["MJR AUDACY DIAGNOSTIC v39"]

    if sync_playwright is None:
        diag_path.write_text(
            "MJR AUDACY DIAGNOSTIC v39\nPlaywright unavailable\n",
            encoding="utf-8",
        )
        return str(diag_path)

    parsed = urlparse(src["URL"])
    base = f"{parsed.scheme}://{parsed.netloc}"

    entry_urls = [
        src["URL"],
        base + "/jobs/intro",
        base + "/jobs/search?ss=1",
        base + "/jobs/search?ss=1&in_iframe=1",
    ]

    # De-duplicate while preserving order.
    entry_urls = list(dict.fromkeys(entry_urls))

    requests_seen = []
    responses_seen = []

    try:
        with sync_playwright() as p:
            browser = p.chromium.launch(
                headless=True,
                args=["--disable-dev-shm-usage", "--no-sandbox"],
            )
            context = browser.new_context(
                user_agent=SESSION.headers.get(
                    "User-Agent",
                    "MJR-Jobs-Feed/1.0 (+https://www.mediajobsreport.com)",
                ),
                viewport={"width": 1440, "height": 1100},
            )

            for entry_index, entry_url in enumerate(entry_urls):
                lines.append("")
                lines.append("=" * 72)
                lines.append(f"ENTRY {entry_index}: {entry_url}")
                lines.append("=" * 72)

                page = context.new_page()
                page.set_default_timeout(15000)

                page.on(
                    "request",
                    lambda req_: requests_seen.append(req_.url)
                    if any(k in req_.url.lower() for k in ("job", "icims", "search", "api"))
                    else None,
                )
                page.on(
                    "response",
                    lambda resp: responses_seen.append(f"{resp.status} {resp.url}")
                    if any(k in resp.url.lower() for k in ("job", "icims", "search", "api"))
                    else None,
                )

                _v28_before_request(entry_url)

                nav_error = None
                try:
                    page.goto(entry_url, wait_until="commit", timeout=15000)
                except Exception as e:
                    nav_error = repr(e)
                    lines.append(f"goto_error={nav_error}")

                # Give scripts/frames a bounded opportunity to populate.
                try:
                    page.wait_for_timeout(5000)
                except Exception:
                    pass

                lines.append(f"Current page URL: {page.url}")
                try:
                    lines.append(f"Title: {page.title()}")
                except Exception as e:
                    lines.append(f"title_error={repr(e)}")

                frames = page.frames
                lines.append(f"Frame count: {len(frames)}")

                all_ids = set()
                all_links = []

                for i, frame in enumerate(frames):
                    fu = frame.url or ""
                    lines.append("")
                    lines.append(f"--- ENTRY {entry_index} FRAME {i} ---")
                    lines.append(f"URL: {fu}")

                    try:
                        html = frame.content()
                    except Exception as e:
                        html = ""
                        lines.append(f"content_error={repr(e)}")

                    frame_file = html_dir / f"entry-{entry_index}-frame-{i}.html"
                    frame_file.write_text(html[:500000], encoding="utf-8")
                    lines.append(f"HTML chars captured: {min(len(html), 500000)}")

                    ids = set(re.findall(r"/jobs/(\d+)/", html, re.I))
                    ids.update(re.findall(r'"jobId"\s*:\s*"?(\d+)"?', html, re.I))
                    ids.update(re.findall(r'job(?:Id|ID|id)[=:\s"\']+(\d+)', html, re.I))
                    all_ids.update(ids)

                    hrefs = re.findall(r'href=["\']([^"\']+)["\']', html, re.I)
                    interesting = []
                    for href in hrefs:
                        lh = href.lower()
                        if any(k in lh for k in ("job", "search", "icims", "apply", "requisition")):
                            interesting.append(urljoin(fu or entry_url, href))
                    interesting = list(dict.fromkeys(interesting))
                    all_links.extend(interesting)

                    lines.append(f"Job-like IDs: {len(ids)}")
                    for job_id in sorted(ids)[:200]:
                        lines.append(f"ID {job_id}")

                    lines.append(f"Interesting hrefs: {len(interesting)}")
                    for h in interesting[:200]:
                        lines.append(h)

                    # Compact marker snippets.
                    low = html.lower()
                    snips = 0
                    for marker in ("job", "requisition", "apply", "icims", "data-", "onclick", "iframe"):
                        pos = 0
                        while snips < 50:
                            j = low.find(marker, pos)
                            if j < 0:
                                break
                            a = max(0, j - 140)
                            b = min(len(html), j + 340)
                            lines.append(
                                f"[{marker}] " + re.sub(r"\s+", " ", html[a:b])
                            )
                            pos = j + len(marker)
                            snips += 1

                lines.append("")
                lines.append(f"ENTRY {entry_index} UNIQUE IDS: {len(all_ids)}")
                for x in sorted(all_ids)[:300]:
                    lines.append(x)

                lines.append("")
                lines.append(f"ENTRY {entry_index} UNIQUE LINKS: {len(set(all_links))}")
                for h in list(dict.fromkeys(all_links))[:300]:
                    lines.append(h)

                try:
                    page.close()
                except Exception:
                    pass

            lines.append("")
            lines.append("=== ALL NETWORK REQUESTS ===")
            for u in list(dict.fromkeys(requests_seen))[:500]:
                lines.append(u)
            if not requests_seen:
                lines.append("(none)")

            lines.append("")
            lines.append("=== ALL NETWORK RESPONSES ===")
            for u in list(dict.fromkeys(responses_seen))[:500]:
                lines.append(u)
            if not responses_seen:
                lines.append("(none)")

            browser.close()

    except Exception as e:
        lines.append("")
        lines.append("=== DIAGNOSTIC FATAL ERROR ===")
        lines.append(repr(e))

    finally:
        diag_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        print(f"Audacy diagnostic written: {diag_path}")

    return str(diag_path)

# ============================================================
# v31 SALEM RENDERED DIAGNOSTICS
# ============================================================

def salem_render_diagnostics_v31(src):
    """
    v35 Salem iframe diagnostics.
    Always writes a compact diagnostic plus a bounded HTML capture of the
    rendered iCIMS results frame.
    """
    diag_path = Path(os.getenv("MJR_DIAGNOSTIC", "mjr-salem-diagnostic.txt"))
    html_path = Path("mjr-salem-iframe.html")
    lines = ["MJR SALEM DIAGNOSTIC v35"]

    try:
        if sync_playwright is None:
            raise RuntimeError("Playwright unavailable")

        parsed = urlparse(src["URL"])
        base = f"{parsed.scheme}://{parsed.netloc}"
        start_url = base + "/jobs/search?ss=1&searchRelation=keyword_all"
        lines.append(f"Start URL: {start_url}")

        with sync_playwright() as p:
            browser = p.chromium.launch(
                headless=True,
                args=["--disable-dev-shm-usage", "--no-sandbox"],
            )
            context = browser.new_context(
                user_agent=SESSION.headers.get(
                    "User-Agent",
                    "MJR-Jobs-Feed/1.0 (+https://www.mediajobsreport.com)",
                ),
                viewport={"width": 1440, "height": 1000},
            )
            page = context.new_page()
            page.set_default_timeout(20000)

            _v28_before_request(start_url)
            page.goto(start_url, wait_until="domcontentloaded", timeout=30000)
            try:
                page.wait_for_load_state("networkidle", timeout=12000)
            except Exception:
                pass
            page.wait_for_timeout(2200)

            frames = []
            for frame in page.frames:
                fu = frame.url or ""
                up = urlparse(fu)
                if (
                    up.netloc.lower() == parsed.netloc.lower()
                    and "/jobs/search" in up.path.lower()
                ):
                    frames.append(frame)

            lines.append(f"Matching search frames: {len(frames)}")
            for i, frame in enumerate(frames):
                lines.append(f"Frame {i}: {frame.url}")

            target = None
            for frame in frames:
                if "in_iframe=1" in (frame.url or ""):
                    target = frame
                    break
            if target is None and frames:
                target = frames[-1]

            if target is None:
                raise RuntimeError("No Salem iCIMS search-results frame found")

            html = target.content()
            max_chars = 500000
            html_path.write_text(html[:max_chars], encoding="utf-8")
            lines.append(f"Captured iframe HTML chars: {min(len(html), max_chars)}")
            lines.append(f"Full rendered iframe HTML chars: {len(html)}")

            ids = set()
            patterns = [
                r"/jobs/(\d+)",
                r"job(?:Id|ID|id)[=:\s\"']+(\d+)",
                r"req(?:Id|ID|id)[=:\s\"']+(\d+)",
                r"data-[^=]*job[^=]*=[\"']?(\d+)",
                r"value=[\"']?(\d{3,})[\"']?",
            ]
            for pat in patterns:
                for match in re.findall(pat, html, re.I):
                    ids.add(str(match))

            lines.append("")
            lines.append("=== NUMERIC JOB-LIKE IDS ===")
            lines.extend(sorted(ids)[:300] or ["(none)"])

            actions = re.findall(
                r"<form[^>]+action=[\"']([^\"']+)[\"']",
                html,
                re.I,
            )
            lines.append("")
            lines.append("=== FORM ACTIONS ===")
            lines.extend(
                [urljoin(target.url, a) for a in list(dict.fromkeys(actions))[:100]]
                or ["(none)"]
            )

            attrs = re.findall(
                r"(data-[a-z0-9_-]*(?:job|req|requisition)[a-z0-9_-]*=[\"'][^\"']+[\"'])",
                html,
                re.I,
            )
            lines.append("")
            lines.append("=== JOB/REQ DATA ATTRIBUTES ===")
            lines.extend(list(dict.fromkeys(attrs))[:200] or ["(none)"])

            hrefs = re.findall(r"href=[\"']([^\"']+)[\"']", html, re.I)
            interesting = []
            for href in hrefs:
                lh = href.lower()
                if any(k in lh for k in ("job", "search", "icims", "requisition", "posting")):
                    interesting.append(urljoin(target.url, href))
            lines.append("")
            lines.append("=== INTERESTING HREFS ===")
            lines.extend(list(dict.fromkeys(interesting))[:200] or ["(none)"])

            low = html.lower()
            lines.append("")
            lines.append("=== MARKER SNIPPETS ===")
            count = 0
            for marker in ("job", "requisition", "posting", "icims", "data-", "onclick", "form"):
                pos = 0
                while count < 80:
                    idx = low.find(marker, pos)
                    if idx < 0:
                        break
                    a = max(0, idx - 180)
                    b = min(len(html), idx + 420)
                    snippet = re.sub(r"\s+", " ", html[a:b])
                    lines.append(f"[{marker}] {snippet}")
                    pos = idx + len(marker)
                    count += 1
            if count == 0:
                lines.append("(none)")

            browser.close()

    except Exception as e:
        lines.append("")
        lines.append("=== DIAGNOSTIC ERROR ===")
        lines.append(repr(e))

    finally:
        diag_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        if not html_path.exists():
            html_path.write_text(
                "<!-- Salem iframe HTML was not captured. See diagnostic file. -->\n",
                encoding="utf-8",
            )
        print(f"Salem diagnostic written: {diag_path}")
        print(f"Salem iframe capture written: {html_path}")

    return str(diag_path)


def voiceover_sources_test():
    """Targeted test of public, direct voiceover job sources.

    Only genuine voice-performance titles in the United States or Canada are
    accepted. Speech testing, transcription, validation and generic AI data
    collection roles are intentionally excluded. Source wording is retained.
    """
    collected = []
    audit_rows = []
    title_pattern = re.compile(
        r"\b(voice[ -]?over artist|voice actor|voice actress|voice talent|"
        r"audiobook narrator|audio book narrator|dubbing artist|dubbing actor|"
        r"narration artist|professional narrator)\b",
        re.I,
    )

    def allowed_country(location, description=""):
        country = infer_country(location, "", description)
        low = clean(location).lower()
        explicitly_foreign = any(
            marker in low
            for marker in (
                "australia", "united kingdom", " uk", "new zealand", "singapore",
                "south africa", "portugal", "belgium", "switzerland", "germany",
                "france", "italy", "spain", "indonesia", "vietnam", "qatar",
                "saudi arabia", "united arab emirates", "laos", "taiwan",
            )
        )
        return country in {"US", "CA"} and not explicitly_foreign

    # TSMG exposes a public Lever feed. Query its audio team first to avoid
    # downloading its very large unrelated global board.
    try:
        endpoint = "https://api.lever.co/v0/postings/tsmg"
        r = req(
            "GET",
            endpoint,
            params={
                "mode": "json",
                "team": "Audio Data Collection",
                "limit": "100",
            },
        )
        rows = r.json()
        if not isinstance(rows, list):
            rows = []
        matched = 0
        stale = 0
        for row in rows:
            title = clean(row.get("text", ""))
            if not title_pattern.search(title):
                continue
            categories = row.get("categories") or {}
            location = clean(categories.get("location", ""))
            plain = clean(row.get("descriptionPlain", ""))
            if not allowed_country(location, plain):
                continue
            created_ms = row.get("createdAt")
            try:
                posted = datetime.fromtimestamp(
                    float(created_ms) / 1000.0,
                    tz=ZoneInfo("UTC"),
                ).date()
            except Exception:
                posted = None
            if not posted or posted < CUTOFF:
                stale += 1
                continue

            parts = []
            if row.get("description"):
                parts.append(str(row.get("description")))
            elif plain:
                parts.append(f"<p>{html.escape(plain)}</p>")
            for block in row.get("lists") or []:
                heading = clean(block.get("text", ""))
                content = str(block.get("content") or "")
                if heading:
                    parts.append(f"<h3>{html.escape(heading)}</h3>")
                if content:
                    parts.append(f"<ul>{content}</ul>" if "<li" in content.lower() else content)
            if row.get("additional"):
                parts.append(str(row.get("additional")))
            description = format_description("".join(parts))
            if len(strip_html(description)) < 200:
                continue

            apply_url = clean(row.get("hostedUrl") or row.get("applyUrl") or "")
            if not apply_url:
                continue
            commitment = clean(categories.get("commitment", ""))
            role_type = "Contract" if re.search(r"\b(project|contract)\b", f"{commitment} {plain}", re.I) else jobtype(title, commitment)
            collected.append(
                Job(
                    clean(row.get("id", "")) or hashlib.sha1(apply_url.encode()).hexdigest()[:16],
                    title,
                    "TSMG",
                    description,
                    posted,
                    role_type,
                    "Voiceover",
                    apply_url,
                    "https://jobs.lever.co/tsmg",
                    "https://thesocialmediagroup.com/",
                    "",
                    "Remote" if re.search(r"\bremote\b", location, re.I) else normalize_work_arrangement(description, location),
                    location,
                    "",
                    infer_country(location, "TSMG", description),
                    None,
                )
            )
            matched += 1
        audit_rows.append([
            "TSMG",
            "Lever",
            "https://jobs.lever.co/tsmg",
            "ok" if matched else "zero_or_no_fresh_voiceover_jobs",
            matched,
            f"voiceover_matches={matched}; stale_matches={stale}; rows_checked={len(rows)}",
        ])
    except Exception as e:
        audit_rows.append(["TSMG", "Lever", "https://jobs.lever.co/tsmg", "error", 0, repr(e)])

    # Filmless has a genuine direct voiceover posting on SmartRecruiters. Its
    # released date is honored, so an old evergreen ad is audited but does not
    # enter MJR's time-limited feed.
    try:
        endpoint = "https://api.smartrecruiters.com/v1/companies/Filmless/postings"
        r = req("GET", endpoint, params={"limit": "100"})
        payload = r.json()
        rows = payload.get("content", []) if isinstance(payload, dict) else []
        matched = 0
        stale = 0
        for summary in rows:
            title = clean(summary.get("name", ""))
            if not title_pattern.search(title):
                continue
            detail_url = clean(summary.get("ref", ""))
            detail = req("GET", detail_url).json() if detail_url else summary
            location_obj = detail.get("location") or {}
            location = clean(location_obj.get("fullLocation") or ", ".join(
                x for x in [location_obj.get("city"), location_obj.get("region")] if x
            ))
            if not allowed_country(location):
                continue
            posted = pdate(detail.get("releasedDate"))
            if not posted or posted < CUTOFF:
                stale += 1
                continue
            sections = ((detail.get("jobAd") or {}).get("sections") or {})
            description = format_description("".join(
                str(section.get("text") or "")
                for section in sections.values()
                if isinstance(section, dict)
            ))
            apply_url = clean(detail.get("applyUrl") or "")
            if len(strip_html(description)) < 200 or not apply_url:
                continue
            employment = clean((detail.get("typeOfEmployment") or {}).get("label", ""))
            collected.append(Job(
                clean(detail.get("id", "")) or hashlib.sha1(apply_url.encode()).hexdigest()[:16],
                title, "Filmless", description, posted, jobtype(title, employment),
                "Voiceover", apply_url, "https://jobs.smartrecruiters.com/Filmless",
                "https://www.filmless.com/", "", "Remote" if location_obj.get("remote") else "On-Site",
                location, clean(location_obj.get("region", "")), "US", None,
            ))
            matched += 1
        audit_rows.append([
            "Filmless", "SmartRecruiters", "https://jobs.smartrecruiters.com/Filmless",
            "ok" if matched else "zero_or_no_fresh_voiceover_jobs", matched,
            f"voiceover_matches={matched}; stale_matches={stale}; rows_checked={len(rows)}",
        ])
    except Exception as e:
        audit_rows.append(["Filmless", "SmartRecruiters", "https://jobs.smartrecruiters.com/Filmless", "error", 0, repr(e)])

    # Appen's board is checked because it carries speech/recording projects,
    # but only genuine voice-performance titles may pass this category gate.
    try:
        endpoint = "https://api.lever.co/v0/postings/appen"
        r = req("GET", endpoint, params={"mode": "json"})
        rows = r.json()
        if not isinstance(rows, list):
            rows = []
        candidates = [row for row in rows if title_pattern.search(clean(row.get("text", "")))]
        audit_rows.append([
            "CrowdGen/Appen", "Lever", "https://jobs.lever.co/appen",
            "candidate_titles_found" if candidates else "no_qualifying_voiceover_titles",
            0,
            f"genuine_voiceover_titles={len(candidates)}; rows_checked={len(rows)}; speech testing and validation excluded",
        ])
    except Exception as e:
        audit_rows.append(["CrowdGen/Appen", "Lever", "https://jobs.lever.co/appen", "error", 0, repr(e)])

    print(f"Voiceover source test: {len(collected)} fresh qualifying jobs")
    return collected, audit_rows


def careeronestop_townsquare_test():
    """Controlled CareerOneStop job-search test for Townsquare Media.

    CareerOneStop fields are retained as supplied. MJR category, job type and
    work arrangement are separate feed metadata. The employer page is consulted
    only when the API listing does not include a usable job description.
    """
    user_id = clean(os.getenv("CAREERONESTOP_USER_ID", ""))
    token = clean(os.getenv("CAREERONESTOP_API_TOKEN", ""))
    if not user_id or not token:
        raise RuntimeError(
            "CareerOneStop test requested but CAREERONESTOP_USER_ID or "
            "CAREERONESTOP_API_TOKEN is missing"
        )

    segments = [
        user_id,
        "Townsquare Media",  # required nationwide keyword
        "US",                # nationwide search
        "0",                 # radius is ignored for US searches
        "0",                 # relevance sort
        "0",                 # default sort order
        "0",                 # first record
        "250",               # documented maximum page size
        "30",                # postings acquired during the last 30 days
    ]
    endpoint = "https://api.careeronestop.org/v1/jobsearch/" + "/".join(
        quote(str(value), safe="") for value in segments
    )
    api_headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/json",
    }
    try:
        response = req(
            "GET",
            endpoint,
            params={"companyName": "Townsquare Media", "showFilters": "false"},
            headers=api_headers,
        )
    except requests.HTTPError as exc:
        # CareerOneStop has used both IIS route forms. Retry the documented
        # trailing-slash variant only for a route-level 404.
        if getattr(exc.response, "status_code", None) != 404:
            raise
        response = req(
            "GET",
            endpoint + "/",
            params={"companyName": "Townsquare Media", "showFilters": "false"},
            headers=api_headers,
        )
    payload = response.json()

    # Save a credential-free diagnostic so the first test is easy to verify.
    diagnostic = payload
    if isinstance(payload, dict):
        diagnostic = dict(payload)
        for key in list(diagnostic):
            if str(key).lower() in {"token", "authorization", "userid", "user_id"}:
                diagnostic[key] = "[redacted]"
    CAREERONESTOP_DIAGNOSTIC.write_text(
        json.dumps(diagnostic, indent=2, ensure_ascii=False, default=str),
        encoding="utf-8",
    )

    rows = []
    if isinstance(payload, dict):
        for key in ("Jobs", "jobs", "Results", "results", "JobResults", "jobResults"):
            if isinstance(payload.get(key), list):
                rows = payload[key]
                break
        if not rows:
            for value in payload.values():
                if isinstance(value, dict):
                    for key in ("Jobs", "jobs", "Results", "results"):
                        if isinstance(value.get(key), list):
                            rows = value[key]
                            break
                if rows:
                    break
    elif isinstance(payload, list):
        rows = payload

    def value(row, *names):
        if not isinstance(row, dict):
            return ""
        lowered = {str(k).lower(): v for k, v in row.items()}
        for name in names:
            found = row.get(name, lowered.get(name.lower(), ""))
            if found not in (None, "", [], {}):
                return found
        return ""

    out = []
    seen = set()
    for row in rows:
        company = clean(str(value(row, "Company", "CompanyName", "Employer") or ""))
        if "townsquare" not in company.lower():
            continue

        title = clean(str(value(row, "JobTitle", "Title", "PositionTitle") or ""))
        url = clean(str(value(row, "URL", "JobUrl", "JobURL", "ApplyURL") or ""))
        jid = clean(str(value(row, "JvId", "JobId", "JobID", "Id") or ""))
        location = clean(str(value(row, "Location", "JobLocation") or ""))
        desc_raw = value(row, "JobDescription", "Description", "JobDesc")
        description = format_description(str(desc_raw or ""))

        if not title or not url:
            continue

        # Some List Jobs responses are summaries. Use the linked employer page
        # for the description while leaving CareerOneStop-supplied fields intact.
        if len(strip_html(description)) < 200:
            try:
                detail_response = req("GET", url)
                detail_source = {
                    "Company": company,
                    "Industry": "Radio",
                    "URL": url,
                }
                detail_job = _job_from_detail(
                    detail_source,
                    str(getattr(detail_response, "url", "") or url),
                    detail_response.text,
                )
                if detail_job:
                    description = detail_job.description
            except Exception:
                pass

        if len(strip_html(description)) < 200:
            continue

        posted = pdate(str(value(
            row, "Date", "PostedDate", "DatePosted", "AcquisitionDate",
        ) or "")) or TODAY
        if posted < CUTOFF:
            continue

        city = location
        state = ""
        match = re.match(r"^(.+?),\s*([A-Z]{2})(?:\s+\d{5}(?:-\d{4})?)?$", location)
        if match:
            city, state = clean(match.group(1)), match.group(2)

        jid = jid or hashlib.sha1(url.encode()).hexdigest()[:16]
        key = (jid, url.lower())
        if key in seen:
            continue
        seen.add(key)

        out.append(Job(
            f"cos-{jid}",
            title,
            company,
            description,
            posted,
            jobtype(title, description),
            category(title, description, "Radio", company),
            url,
            CAREERONESTOP_SOURCE,
            CAREERONESTOP_SOURCE,
            "",
            normalize_work_arrangement(description, location, title),
            city,
            state,
            "US",
        ))

    print(f"CareerOneStop Townsquare Media test: {len(rows)} API rows, {len(out)} qualifying jobs")
    return out

def amazon_music_jobs(src):
    """Collect current Amazon Music roles from Amazon's rendered jobs board."""
    if sync_playwright is None:
        raise RuntimeError("Playwright is required for Amazon Music's rendered jobs board")

    listing_url = src["URL"]
    board_host = (urlparse(listing_url).hostname or "").lower().removeprefix("www.")
    cards_by_id = {}

    with sync_playwright() as p:
        browser = p.chromium.launch(headless=True, args=["--no-sandbox", "--disable-dev-shm-usage"])
        page = browser.new_page(
            user_agent=SESSION.headers.get(
                "User-Agent",
                "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/130 Safari/537.36",
            ),
            viewport={"width": 1365, "height": 1000},
        )
        try:
            page.goto(listing_url, wait_until="domcontentloaded", timeout=60000)
            page.locator('a[href^="/jobs/"]').first.wait_for(state="attached", timeout=45000)
            page.wait_for_timeout(1200)

            page_buttons = page.locator(
                'button[data-test-component="StencilPaginationButton"][data-test-id]'
            )
            page_numbers = []
            for button in page_buttons.all():
                value = button.get_attribute("data-test-id")
                if value and value.isdigit():
                    page_numbers.append(int(value))
            page_count = min(max(page_numbers or [1]), 10)

            for page_number in range(1, page_count + 1):
                if page_number > 1:
                    old_first = page.locator('a[href^="/jobs/"]').first.get_attribute("href")
                    target = page.locator(
                        'button[data-test-component="StencilPaginationButton"]'
                        f'[data-test-id="{page_number}"]'
                    )
                    if target.count() == 0:
                        break
                    target.click(timeout=15000)
                    try:
                        page.wait_for_function(
                            """(oldHref) => {
                                const first = document.querySelector('a[href^="/jobs/"]');
                                return first && first.getAttribute("href") !== oldHref;
                            }""",
                            arg=old_first,
                            timeout=30000,
                        )
                    except Exception as page_error:
                        current_first = page.locator('a[href^="/jobs/"]').first.get_attribute("href")
                        if current_first == old_first:
                            print(
                                "Amazon Music pagination did not advance; "
                                f"keeping {len(cards_by_id)} listings already collected: {page_error}"
                            )
                            break

                cards = page.locator('div[class*="job-card-module_root"]')
                rows = cards.evaluate_all(
                    """cards => cards.map(card => {
                        const link = card.querySelector('a[href^="/jobs/"]');
                        const location = card.querySelector('[class*="map-location-to-element-module_item"]');
                        const text = card.innerText || "";
                        const match = text.match(/Updated:\s*(\d{1,2}\/\d{1,2}\/\d{4})/i);
                        return {
                            url: link ? new URL(link.href, location?.baseURI || document.baseURI).href : "",
                            title: link ? (link.innerText || "").trim() : "",
                            location: location ? (location.innerText || "").trim() : "",
                            updated: match ? match[1] : ""
                        };
                    })"""
                )
                for row in rows:
                    match = re.search(r"/jobs/(\d+)(?:/|$)", urlparse(row.get("url", "")).path)
                    if not match:
                        continue
                    job_id = match.group(1)
                    if (urlparse(row["url"]).hostname or "").lower().removeprefix("www.") != board_host:
                        continue
                    posted = pdate(row.get("updated", ""))
                    title = clean(row.get("title", ""))
                    if not posted or not title:
                        continue
                    if posted < feed_cutoff(jobtype(title)):
                        continue
                    row["id"] = job_id
                    row["date"] = posted
                    cards_by_id[job_id] = row

            out = []
            for row in cards_by_id.values():
                try:
                    page.goto(row["url"], wait_until="domcontentloaded", timeout=60000)
                    page.locator("h1").first.wait_for(state="attached", timeout=30000)
                    detail = BeautifulSoup(page.content(), "html.parser")
                    heading = detail.find("h1")
                    title = clean(heading.get_text(" ")) if heading else row["title"]
                    body = detail.select_one('[class*="job-detail-body"]') or detail.find("main") or detail
                    description = format_description(str(body))
                    if len(strip_html(description)) < 200:
                        continue
                    location = clean(row.get("location", ""))
                    if not location:
                        location_node = detail.select_one("div.association.location-icon")
                        if location_node:
                            location_lines = [
                                clean(value)
                                for value in location_node.get_text("\n", strip=True).splitlines()
                                if clean(value)
                            ]
                            location = location_lines[0] if location_lines else ""
                    posted = row["date"]

                    city, state = "", ""
                    country = infer_country(location, src["Company"], description)
                    parts = [clean(part) for part in location.split(",") if clean(part)]
                    if parts:
                        tokens = {part.upper() for part in parts}
                        # MJR's feed is US/Canada focused. Amazon Music's team
                        # board includes many international openings; never
                        # label those as US because infer_country defaults US.
                        foreign_markers = {
                            "IND", "INDIA", "MEX", "MEXICO", "DEU", "GERMANY",
                            "JPN", "JAPAN", "GBR", "UNITED KINGDOM", "CRI",
                            "COSTA RICA",
                        }
                        if tokens & foreign_markers:
                            continue
                        if parts[0].upper() in {"USA", "US", "UNITED STATES"}:
                            city = parts[-1]
                            state = parts[1] if len(parts) > 2 else ""
                        elif parts[-1].upper() in {"USA", "US", "UNITED STATES"}:
                            city = parts[0]
                            state = parts[1] if len(parts) > 2 else ""
                        elif len(parts) >= 2:
                            city = parts[0]
                            state = parts[1] if len(parts) > 2 else ""
                        else:
                            city = parts[0]

                    out.append(Job(
                        row["id"],
                        title,
                        src["Company"],
                        description,
                        posted,
                        jobtype(title, strip_html(description)),
                        category(title, description, src["Industry"], src["Company"]),
                        page.url,
                        listing_url,
                        listing_url,
                        "",
                        normalize_work_arrangement(description, location, title),
                        city,
                        state,
                        country,
                    ))
                except Exception as exc:
                    print(f"Amazon Music detail skipped {row.get('url')}: {exc}")

            print(
                f"Amazon Music rendered board: pages={page_count} "
                f"recent_listings={len(cards_by_id)} validated={len(out)}"
            )
            return out
        finally:
            browser.close()



def amazon_mgm_jobs(src):
    """Read Amazon's public studio search and keep only US/Canadian studio roles."""
    endpoint = "https://www.amazon.jobs/en/search.json"
    jobs = []
    for offset in range(0, 500, 50):
        response = req("GET", endpoint, params={
            "base_query": "Amazon MGM Studios", "result_limit": 50, "offset": offset,
        })
        response.raise_for_status()
        result = response.json()
        rows = result["jobs"]
        for row in rows:
            country = {"USA": "US", "CAN": "CA"}.get(row.get("country_code"))
            title = clean(row.get("title"))
            team = (row.get("team") or {}).get("label")
            if not country or not title or not (
                team == "team-amazonstudios" or re.search(r"amazon (?:& )?mgm studios", title, re.I)
            ):
                continue
            posted = pdate(row.get("posted_date"))
            path = row.get("job_path") or ""
            description = format_description(row.get("description"))
            role_type = jobtype(title, "Internship" if row.get("is_intern") else row.get("job_schedule_type") or "")
            if not posted or not job_is_fresh_date(posted, role_type, src["Company"]):
                continue
            if not path.startswith("/en/jobs/") or len(strip_html(description)) < 200:
                continue
            city = clean(row.get("city"))
            state = clean(row.get("state"))
            jobs.append(Job(
                str(row["id"]), title, src["Company"], description, posted, role_type,
                category(title, description, src["Industry"], src["Company"]),
                urljoin(endpoint, path), src["URL"], src["URL"], "",
                normalize_work_arrangement(description, f"{city}, {state}", title),
                city, state, country,
            ))
        if not rows or offset + len(rows) >= result["hits"]:
            break
    return jobs


def netflix_jobs(src):
    """Read Netflix's public listings and validate recent jobs on their detail pages."""
    endpoint = urljoin(src["URL"], "/api/apply/v2/jobs")
    jobs = []
    seen = set()
    for offset in range(0, 1000, 10):
        response = req("GET", endpoint, params={
            "domain": "netflix.com", "start": offset, "num": 10,
        })
        response.raise_for_status()
        result = response.json()
        rows = result["positions"]
        for row in rows:
            url = row.get("canonicalPositionUrl") or ""
            regions = row.get("locations") or []
            if not url.startswith(src["URL"] + "/job/") or url in seen or row.get("isPrivate"):
                continue
            if not any(re.search(r"\b(?:United States|Canada)\b", location, re.I) for location in regions):
                continue
            timestamp = row.get("t_create")
            if isinstance(timestamp, (int, float)) and timestamp > 0:
                posted = (date(1970, 1, 1) + timedelta(seconds=timestamp))
                if posted < CUTOFF or not job_is_fresh_date(posted, jobtype(row.get("name") or "", ""), src["Company"]):
                    continue
            seen.add(url)
            job = _recent_detail_job(src, url)
            if job and job_is_fresh(job) and job.country in {"US", "CA"}:
                jobs.append(job)
        if not rows or offset + len(rows) >= result["count"]:
            break
    return jobs


def warner_bros_jobs(src):
    """Read the Warner Bros. brand board's embedded Phenom search results."""
    jobs = []
    seen = set()
    for offset in range(0, 500, 10):
        response = req("GET", src["URL"], params={"from": offset, "s": 1})
        response.raise_for_status()
        marker = '"eagerLoadRefineSearch":'
        _, found, payload = response.text.partition(marker)
        if not found:
            raise ValueError("Warner Bros. board did not include its job results")
        result, _ = json.JSONDecoder().raw_decode(payload.lstrip())
        rows = result["data"]["jobs"]
        for row in rows:
            req_id = row.get("jobId")
            sequence = row.get("jobSeqNo")
            if not req_id or not sequence or req_id in seen or row.get("country") not in {
                "United States of America", "United States", "Canada",
            }:
                continue
            seen.add(req_id)
            posted = pdate(row.get("postedDate"))
            if not posted or not job_is_fresh_date(posted, jobtype(row.get("title") or "", ""), src["Company"]):
                continue
            url = urljoin(src["URL"], f"/global/en/job/{sequence}")
            job = _recent_detail_job(src, url)
            if job and job_is_fresh(job):
                jobs.append(job)
        if not rows or offset + len(rows) >= result["totalHits"]:
            break
    return jobs


def hallmark_ukg(src):
    """Collect Hallmark's US Corporate, Creative, and Internship boards."""
    boards = [
        ("Corporate", "1af38e50-bef2-48c7-8919-d646ae0bee65"),
        ("Creative", "d80ed073-b3ff-4375-ad65-2b03bcbbffb8"),
        ("Internships", "ab752bd2-ff61-4489-a86c-18d808fa6f00"),
    ]
    jobs = []
    seen = set()
    for label, board in boards:
        board_src = dict(
            src,
            URL=f"https://recruiting2.ultipro.com/HAL1009HLLI/JobBoard/{board}/",
        )
        try:
            found = ukg(board_src)
            for job in found:
                if job.id not in seen:
                    seen.add(job.id)
                    jobs.append(job)
            print(f"Hallmark {label}: {len(found)} jobs")
        except Exception as exc:
            print(f"Hallmark {label}: ERROR {type(exc).__name__}: {exc}")
    print(f"Hallmark US boards: collected={len(jobs)}")
    return jobs


def main():
    with SOURCES_FILE.open(
        newline="",
        encoding="utf-8-sig",
    ) as f:
        sources = list(csv.DictReader(f))

    # v54: normalize any legacy Cox Radio source row before filtering/crawling.
    # This prevents an older CSV row or stale branch copy from forcing the
    # radio-only CMG search back into the feed.
    for row in sources:
        company = clean(row.get("Company", "")).lower()
        url = str(row.get("URL", "") or "").lower()
        if company == "cox radio" or (
            "careers.cmg.com" in url and "q=radio" in url
        ):
            row["Industry"] = row.get("Industry") or "Broadcast Media"
            row["Company"] = "Cox Media Group"
            row["ATS"] = "SAP SuccessFactors"
            row["URL"] = "https://careers.cmg.com/go/All-Jobs/9298500/"
            row["Active"] = "True"

    industries = _source_industry_map(sources)
    preimport_events = []

    # Also accept legacy names when they are entered manually.
    if "cox radio" in MJR_TEST_COMPANIES:
        MJR_TEST_COMPANIES.discard("cox radio")
        MJR_TEST_COMPANIES.add("cox media group")
    if "cox radio" in MJR_TARGET_COMPANIES:
        MJR_TARGET_COMPANIES.discard("cox radio")
        MJR_TARGET_COMPANIES.add("cox media group")
        MJR_TARGET_COMPANY_KEYS.discard(_company_test_key("cox radio"))
        MJR_TARGET_COMPANY_KEYS.add(_company_test_key("cox media group"))

    careeronestop_test = "careeronestop" in MJR_TEST_COMPANIES
    voiceover_test = "voiceover" in MJR_TEST_COMPANIES
    voiceover_company_keys = {
        _company_test_key(name)
        for name in ("crowdgen/appen", "tsmg", "filmless")
    }
    voiceover_targeted = bool(voiceover_company_keys & MJR_TARGET_COMPANY_KEYS)
    voiceover_tested_company = bool(voiceover_company_keys & MJR_TEST_COMPANIES)
    # Voiceover employers use a dedicated, strict US/Canada title and date
    # filter. Route tests, targeted runs, and scheduled runs through that path
    # only; the generic ATS collectors admit unrelated transcription and data
    # collection work from these boards.
    voiceover_enabled = (
        voiceover_test
        or voiceover_targeted
        or voiceover_tested_company
        or (not MJR_TEST_COMPANIES and not MJR_TARGET_COMPANIES)
    )
    careeronestop_enabled = (
        os.getenv("CAREERONESTOP_ENABLED", "false").lower() in {"1", "true", "yes"}
        or careeronestop_test
    )

    if MJR_TEST_COMPANIES:
        sources = [s for s in sources if _v28_source_enabled(s)]
        print("TEST MODE companies:", ", ".join(sorted(MJR_TEST_COMPANIES)))
        print(f"TEST MODE source rows: {len(sources)}")
    elif MJR_TARGET_COMPANY_KEYS:
        sources = [
            s for s in sources
            if _company_test_key(s.get("Company", "")) in MJR_TARGET_COMPANY_KEYS
        ]
        print("TARGETED PRODUCTION companies:", ", ".join(sorted(MJR_TARGET_COMPANIES)))
        print(f"TARGETED PRODUCTION source rows: {len(sources)}")

    if voiceover_enabled:
        sources = [
            s for s in sources
            if _company_test_key(s.get("Company", "")) not in voiceover_company_keys
        ]

    jobs = []
    audit = []

    for s in sources:
        if str(s.get("Active", "True")).lower() in ("false", "0", "no"):
            continue

        try:
            a = s["ATS"].lower()

            company_key = clean(s.get("Company", "")).lower()
            company_route_key = _company_test_key(company_key)


            got = (
                associated_press(s)
                if company_key in {"associated press", "associated press (ap)"}
                else connoisseur_paycor(s)
                if company_key == "connoisseur media"
                else midwest_family_direct(s)
                if company_key == "mid-west family of companies"
                else mbs_radio_jobs(s)
                if company_key == "maritime broadcasting system"
                else saga_careers_rss_jobs(s)
                if company_key == "saga communications"
                else renda_media_direct(s)
                if company_key == "renda media"
                else ashby(s)
                if "ashby" in a or "ashbyhq.com" in s.get("URL", "").lower()
                else bmg_careers(s)
                if company_key == "bmg"
                else adams_radio_group(s)
                if company_key == "adams radio group"
                # Let Audacy use its configured ATS (now Workday); keep the
                # legacy iCIMS enumerator as a fallback only for iCIMS sources.
                else nrg_paylocity(s)
                if company_key == "nrg media"
                else paylocity_v18(s)
                if company_key in {
                    "dick broadcasting company",
                    "hope media group",
                    "weigel",
                }
                else siriusxm_v17(s)
                if company_key == "siriusxm"
                else townsquare_greenhouse(s)
                if company_route_key == "townsquare"
                else nbcuniversal_v17(s)
                if company_key == "nbcuniversal"
                else smartrecruiters_v17(s)
                if "smartrecruiters" in a or "smartrecruiters.com" in s.get("URL", "").lower()
                else greenhouse(s)
                if company_key == "tegna"
                else cumulus_v17(s)
                if company_key == "cumulus media"
                else rogers_successfactors(s)
                if company_key == "rogers sports & media"
                else cox_successfactors(s)
                if company_key in {"cox media group", "cox radio"}
                else paramount_successfactors(s)
                if company_route_key == "paramount"
                else fox_public(s)
                if company_route_key == "fox"
                else disney_public(s)
                if company_route_key in {"disney/abc", "espn"} or company_key == "the walt disney studios"
                else bell_phenom(s)
                if company_key == "bell media"
                else wbd_phenom(s)
                if company_key == "cnn"
                else warner_bros_jobs(s)
                if company_key == "warner bros."
                else netflix_jobs(s)
                if company_key == "netflix"
                else amazon_mgm_jobs(s)
                if company_key == "amazon mgm studios"
                else _crawl_rendered_job_board(s, [s["URL"]])
                if company_key == "lionsgate studios"
                else gray_direct(s)
                if company_key == "gray media"
                else hallmark_ukg(s)
                if company_key == "hallmark"
                else bonneville_workday(s)
                if company_key == "bonneville"
                else workday(s)
                if "workday" in a
                else lever(s)
                if "lever" in a or "jobs.lever.co" in s.get("URL", "").lower()
                else greenhouse(s)
                if "greenhouse" in a
                else graham_media_jobs(s)
                if company_key == "graham media"
                else stingray_jobs(s)
                if company_key == "stingray"
                else paylocity(s)
                if "paylocity" in a
                else hubbard_adp_cx(s)
                if company_key == "hubbard broadcasting"
                else npg_adp_cx_rendered(s)
                if company_key == "npg"
                else jobvite_rendered(s)
                if _ats_family(s) == "jobvite"
                else workable(s)
                if _ats_family(s) == "workable"
                else advance_local_adp_cx_rendered(s)
                if company_key == "advance local media"
                else adp(s)
                if "adp" in a
                else dayforce(s)
                if "dayforce" in a
                else salem_icims_v76(s)
                if company_key == "salem media group"
                else icims(s)
                if "icims" in a
                else ukg(s)
                if "ukg" in a or "ultipro" in a
                else oracle_recruiting(s)
                if "oracle recruiting" in a or "oracle cloud" in a
                else paycom(s)
                if "paycom" in a
                else federated_media(s)
                if clean(s.get("Company", "")).lower() == "federated media"
                else connoisseur_media(s)
                if clean(s.get("Company", "")).lower() == "connoisseur media"
                else isolved(s)
                if "isolved" in a or "ourcareerpages" in s.get("URL", "").lower()
                else batch_direct_board(s)
                if clean(s.get("Company", "")).lower() in BATCH_DIRECT_COMPANIES
                else betterteam_active_board(s)
                if _ats_family(s) == "betterteam"
                else jazzhr_active_board(s)
                if _ats_family(s) == "jazzhr"
                else workable(s)
                if _ats_family(s) == "workable"
                else rippling_public_jobs(s)
                if company_key == "daily journal"
                else las_vegas_grand_prix_jobs(s)
                if company_key == "formula 1 las vegas grand prix"
                else ats_html(s)
                if _ats_family(s)
                else amazon_music_jobs(s)
                if company_key == "amazon music"
                else leighton_media_jobs(s)
                if company_key == "leighton media"
                else pamal_broadcasting_jobs(s)
                if company_key == "pamal broadcasting"
                else pattison_media_jobs(s)
                if company_key == "pattison media"
                else stephens_media_group_jobs(s)
                if company_key == "stephens media group"
                else lotus_careers_jobs(s)
                if company_key == "lotus"
                else tbn_careers_jobs(s)
                if company_key == "tbn"
                else newscorp_rendered(s)
                if company_key == "news corp"
                else ogilvy_jobs(s)
                if company_key == "ogilvy"
                else generic(s)
            )

            icims_enumerated = 0
            public_board_enumerated = company_key in PUBLIC_BOARD_ENUMERATION

            # v40: Audacy uses direct iCIMS enumeration with strict
            # ID/title/apply-link validation. Do not use the old wrapper path.
            if not got and company_key == "audacy" and "icims" in a:
                got, icims_enumerated = collect_audacy_v40(s)

            # v37: Generic modern-iCIMS recovery. Only runs when the normal
            # collector returned zero. This is now the preferred path for
            # Audacy, EMF/K-LOVE, Salem, and other zero-result iCIMS portals.
            if not got and company_key != "audacy" and (
                "icims" in a
                or company_key == "educational media foundation"
                or "careers-kloveair1.icims.com" in s.get("URL", "").lower()
            ):
                generic_icims_jobs, icims_enumerated = collect_icims_rendered_generic(s)
                if generic_icims_jobs:
                    got = generic_icims_jobs

            # v38: targeted Audacy diagnostics when enumeration still fails.
            # v42: no automatic Audacy diagnostics here. Enumeration and
            # fresh-job validation are now the test; avoid consuming the
            # per-domain request budget with duplicate diagnostic fetches.

            # Keep Salem diagnostics available only when specifically tested.
            if not got and company_key == "salem media group" and MJR_TEST_COMPANIES:
                try:
                    salem_render_diagnostics_v31(s)
                except Exception as e:
                    print(f"Salem diagnostic failed: {e}")

            if not got and not public_board_enumerated:
                got = structured_jobs_v27(s)

            if not got and not public_board_enumerated and company_key in V25_FAST_RADIO_TARGETS:
                if company_key == "educational media foundation":
                    got = emf_v26_narrow(s)
                else:
                    got = radio_direct_v25(s)

            if not got and not public_board_enumerated and company_key in V23_RADIO_TARGETS:
                got = radio_targeted_v23(s)

            if not got and not public_board_enumerated and company_key in RADIO_RECOVERY_COMPANIES:
                got = radio_recovery(s)

            # Salem's podcast account-executive roles are commercial sales
            # positions even though the source company is radio-first. Enforce
            # this after each collector so no source-specific parsing path can
            # inherit the Radio fallback for these titles.
            if company_key == "salem media group":
                for _j in got:
                    if re.search(r"\baccount executive\b", clean(_j.title), re.I):
                        _j.category = "Sales & Marketing"

            # Apply the narrow source/employer scope filters before state
            # reconciliation so rejected postings never enter retained state.
            scope_rejected = []
            got, scope_rejected = apply_preimport_rules(got, industries, preimport_events)
            if scope_rejected:
                print(
                    f"{s['Company']} scope filter rejected "
                    f"{len(scope_rejected)} non-media jobs"
                )
                for rejected_job, reason in scope_rejected[:20]:
                    print(f"  REJECTED: {rejected_job.title} — {reason}")

            jobs += got

            eligibility_notes = []
            for _j in got:
                _reasons = []
                if not _j.url:
                    _reasons.append("missing_url")
                if len(_j.description or "") < 200:
                    _reasons.append("description_lt_200")
                if not job_is_fresh(_j):
                    _reasons.append("not_fresh")
                if _j.category not in APPROVED:
                    _reasons.append("unapproved_category=" + str(_j.category))
                if _reasons:
                    eligibility_notes.append(
                        clean(_j.title) + ":" + "|".join(_reasons)
                    )

            # Collector enumeration can be recorded during the crawl.
            public_board_enumerated = company_key in PUBLIC_BOARD_ENUMERATION

            audit.append(
                [
                    s["Company"],
                    s["ATS"],
                    s["URL"],
                    (
                        "ok"
                        if got
                        else "enumerated_no_fresh_jobs"
                        if icims_enumerated or public_board_enumerated
                        else "zero_or_not_enumerable"
                    ),
                    len(got),
                    "; ".join(
                        part for part in [
                            f"enumerated_jobs={PUBLIC_BOARD_ENUMERATION[company_key]}"
                            if public_board_enumerated else (
                                f"enumerated_jobs={icims_enumerated}"
                                if company_key == "audacy"
                                else f"enumerated_detail_urls={icims_enumerated}"
                            ) if icims_enumerated else "",
                            f"non_media_scope_rejected={len(scope_rejected)}"
                            if scope_rejected else "",
                            ("feed_filter_rejected=" + " ; ".join(eligibility_notes[:12]))
                            if eligibility_notes else "",
                        ]
                        if part
                    ),
                ]
            )

        except Exception as e:
            audit.append(
                [
                    s["Company"],
                    s["ATS"],
                    s["URL"],
                    "error",
                    0,
                    repr(e),
                ]
            )

    if careeronestop_enabled:
        try:
            cos_jobs = careeronestop_townsquare_test()
            jobs += cos_jobs
            audit.append([
                "Townsquare Media",
                "CareerOneStop Web API",
                CAREERONESTOP_SOURCE,
                "ok" if cos_jobs else "zero_or_not_enumerable",
                len(cos_jobs),
                "Controlled CareerOneStop test",
            ])
        except Exception as e:
            error_text = repr(e)
            # requests includes the requested URL in HTTP errors. CareerOneStop
            # places the API user ID in that path, so redact both credentials
            # before the audit is printed or uploaded.
            for secret in (
                os.getenv("CAREERONESTOP_USER_ID", ""),
                os.getenv("CAREERONESTOP_API_TOKEN", ""),
            ):
                if secret:
                    error_text = error_text.replace(secret, "[redacted]")
                    error_text = error_text.replace(quote(secret, safe=""), "[redacted]")
            audit.append([
                "Townsquare Media",
                "CareerOneStop Web API",
                CAREERONESTOP_SOURCE,
                "error",
                0,
                error_text,
            ])

    if voiceover_enabled:
        voiceover_jobs, voiceover_audit = voiceover_sources_test()
        jobs += voiceover_jobs
        audit.extend(voiceover_audit)

    jobs, _ = apply_preimport_rules(jobs, industries, preimport_events)
    fresh = [
        j for j in jobs if j.url and len(j.description) >= 200
        and job_is_fresh(j) and j.category in APPROVED
    ]
    jobs = stateful(_prefer_direct_urls(fresh), industries, preimport_events)

    # Final defense covers all fresh and retained jobs, including special sources.
    jobs, final_scope_rejected = apply_preimport_rules(jobs, industries, preimport_events)
    if final_scope_rejected:
        print(f"Final quality filter rejected {len(final_scope_rejected)} jobs")
    jobs = _prefer_direct_urls(jobs)
    jobs, recovered_locations, duplicate_warnings, arrangement_corrections = finalize_jobs(jobs)

    write_xml(jobs)
    write_quality_report(
        jobs,
        recovered_locations,
        duplicate_warnings,
        arrangement_corrections,
        preimport_events,
    )

    with AUDITFILE.open(
        "w",
        newline="",
        encoding="utf-8",
    ) as f:
        w = csv.writer(f)
        w.writerow(
            [
                "company",
                "ats",
                "url",
                "status",
                "jobs_collected",
                "error",
            ]
        )
        w.writerows(audit)

    print("Wrote", len(jobs), "jobs")


if __name__ == "__main__":
    main()
